/*
 * E10 实验：把 FrameOS/quickts 的 JSX 部分单独抽出来，加到上游 QuickJS
 * 2026-06-04（3d5e064）上。来源与许可：
 *
 *   https://github.com/FrameOS/quickts
 *   commit 66e284795ebfafcbdb26efa212370bcf509e3317（2026-11-07）
 *   MIT，Copyright (c) 2017-2021 Fabrice Bellard / Charlie Gordon（见 LICENSE）
 *
 * 这里只保留 JSX，不含 TypeScript 解析、enum、时区等 quickts 的其他改动。
 * 整个文件由 quickjs.c 在 js_parse_seek_token() 之后、CONFIG_QUICKJS_JSX
 * 打开时包含；不定义该宏时 quickjs.c 的行为与上游完全一致。
 *
 *   <Tag a={x} b="y" flag>{child}text</Tag>
 *     ->  FACTORY(Tag, {"a": x, "b": "y", "flag": true}, child, "text")
 *   <>a</>
 *     ->  ["a"]                    （直接发数组，与宿主 acorn 的 Fragment 一致）
 *
 * 工厂收到 (tag, props 或 null, ...children)；名字是编译期宏，默认
 * __wsJsx，可用 -DTS_JSX_FACTORY 覆盖。
 *
 * 语义对齐宿主：标签名、属性名、文本裁剪、命名实体都按
 * script-sdk/host-assets/widget-script/module-transform.js 与
 * acorn-jsx 5.3.2 的规则处理（E10 第二阶段前半，2026-12-10）：
 *
 *   - 简单标签必须是大写开头的 JS 标识符；小写/含 - : $ _ 开头的简单
 *     标签按宿主文案报错。
 *   - 成员标签（ui.Card、A.B.C）是表达式，首段允许小写；每段必须是
 *     JS 标识符。
 *   - Fragment 发数组，不再调用 __wsFragment。
 *   - 文本先按 acorn 规则解实体（完整 XHTML 1.0 命名实体 + 数值实体），
 *     再按 module-transform.js 的 cleanJsxText 裁剪：制表符换成空格，
 *     行首行尾空白与空行去掉，行间并成一个空格。
 *   - 文本里裸的 '>'、'}' 报错（acorn-jsx 的提示）；命名空间属性、
 *     空表达式属性 x={} 也按宿主文案报错。
 *
 * JSX 子节点不是 JavaScript token，所以这里直接扫描原始源码字节；每遇到
 * 一个 {…} 就把控制权交回真正的 tokenizer：把 s->buf_ptr 指向 '{' 之后的
 * 字节，调用 next_token()，让 js_parse_assign_expr() 生成值，再从
 * s->buf_ptr（停在 '}' 之后）继续原始扫描。这样不需要第二套 tokenizer。
 *
 * 与 quickts 原文件的差别：删掉了元素上的 TypeScript 类型实参分支
 * （quickts_jsx_skip_type_args），因为本次不启用 TS；Fragment 改为发数组。
 */

#ifndef TS_JSX_FACTORY
#define TS_JSX_FACTORY  "__wsJsx"
#endif

#define TS_JSX_MAX_DEPTH 32

/* 生成的 XHTML 1.0 命名实体表（tools/gen-jsx-entities.mjs）。 */
#include "quickts_jsx_entities.h"

static __exception int js_parse_assign_expr(JSParseState *s);

/* 下面两个 helper 在 quickts 里属于 quickts_enum.h；JSX 只用到这两个，
   为避免把 enum 一起带进来，这里单独保留。 */
static __exception int ts_emit_string(JSParseState *s, const char *str, size_t len)
{
    JSValue v = JS_NewStringLen(s->ctx, str, len);
    int ret;

    if (JS_IsException(v))
        return -1;
    ret = emit_push_const(s, v, TRUE);
    JS_FreeValue(s->ctx, v);
    return ret;
}

static void ts_emit_get_var(JSParseState *s, JSAtom name)
{
    emit_op(s, OP_scope_get_var);
    emit_atom(s, name);
    emit_u16(s, s->cur_func->scope_level);
}

typedef struct {
    char *buf;
    size_t len;
    size_t size;
    BOOL failed;
} TSBuf;

static void ts_buf_init(TSBuf *b)
{
    b->buf = NULL;
    b->len = 0;
    b->size = 0;
    b->failed = FALSE;
}

static void ts_buf_free(JSContext *ctx, TSBuf *b)
{
    js_free(ctx, b->buf);
    b->buf = NULL;
}

static void ts_buf_putc(JSContext *ctx, TSBuf *b, int c)
{
    if (b->failed)
        return;
    if (b->len + 1 > b->size) {
        size_t size = b->size ? b->size * 2 : 64;
        char *buf = js_realloc(ctx, b->buf, size);
        if (!buf) {
            b->failed = TRUE;
            return;
        }
        b->buf = buf;
        b->size = size;
    }
    b->buf[b->len++] = (char)c;
}

/* 码点按 UTF-8 写入缓冲区。数值实体的值已经按 acorn 的
   String.fromCharCode 语义截到 16 位，因此这里可能收到代理区码点；
   QuickJS 的 UTF-8 解码接受 3 字节代理编码，字符串里保留同一个码元，
   与 acorn 一致。 */
static void ts_buf_put_utf8(JSContext *ctx, TSBuf *b, uint32_t c)
{
    if (c < 0x80) {
        ts_buf_putc(ctx, b, c);
    } else if (c < 0x800) {
        ts_buf_putc(ctx, b, 0xc0 | (c >> 6));
        ts_buf_putc(ctx, b, 0x80 | (c & 0x3f));
    } else if (c < 0x10000) {
        ts_buf_putc(ctx, b, 0xe0 | (c >> 12));
        ts_buf_putc(ctx, b, 0x80 | ((c >> 6) & 0x3f));
        ts_buf_putc(ctx, b, 0x80 | (c & 0x3f));
    } else {
        ts_buf_putc(ctx, b, 0xf0 | (c >> 18));
        ts_buf_putc(ctx, b, 0x80 | ((c >> 12) & 0x3f));
        ts_buf_putc(ctx, b, 0x80 | ((c >> 6) & 0x3f));
        ts_buf_putc(ctx, b, 0x80 | (c & 0x3f));
    }
}

/* JSX 扫描跑在 tokenizer 前面，s->token 是旧的；错误位置直接按原始指针报。 */
#define ts_jsx_error(s, p, msg) js_parse_error_pos(s, p, "%s", msg)

static BOOL ts_jsx_space(int c)
{
    return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f' || c == '\v';
}

/* 标签内部 // 与块注释按注释处理，不算文本。 */
static const uint8_t *ts_jsx_skip_space(const uint8_t *p, const uint8_t *end)
{
    for (;;) {
        while (p < end && ts_jsx_space(*p))
            p++;
        if (p + 1 < end && p[0] == '/' && p[1] == '/') {
            p += 2;
            while (p < end && *p != '\n')
                p++;
            continue;
        }
        if (p + 1 < end && p[0] == '/' && p[1] == '*') {
            p += 2;
            while (p + 1 < end && !(p[0] == '*' && p[1] == '/'))
                p++;
            p = (p + 1 < end) ? p + 2 : end;
            continue;
        }
        return p;
    }
}

/* JSX 名字字符：acorn-jsx 的 jsx_readWord 读标识符字符与 '-'，另外
   这里把 ':' 与 '.' 也吃进来，稍后按 acorn 的规则拆开校验。非 ASCII
   字节（>=0x80）也算名字字符，与 acorn 的 unicode 标识符一致。 */
static BOOL ts_jsx_name_char(int c)
{
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
        (c >= '0' && c <= '9') || c == '_' || c == '$' ||
        c == '-' || c == ':' || c == '.' || c >= 0x80;
}

/* 宿主 module-transform.js 的 JS_IDENTIFIER：ASCII 字母数字 _ $，
   首字符不能是数字。小写标签、成员标签的每一段都按它校验。 */
static BOOL ts_jsx_host_ident_char(int c)
{
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
        (c >= '0' && c <= '9') || c == '_' || c == '$';
}

static BOOL ts_jsx_host_identifier(const char *s, size_t len)
{
    size_t i;

    if (len == 0 || !ts_jsx_host_ident_char((uint8_t)s[0]) ||
        (s[0] >= '0' && s[0] <= '9'))
        return FALSE;
    for (i = 1; i < len; i++)
        if (!ts_jsx_host_ident_char((uint8_t)s[i]))
            return FALSE;
    return TRUE;
}

/* 属性名按 acorn-jsx 的 jsx_readWord：首字符是标识符起始（允许 unicode），
   后续是标识符字符或 '-'。命名空间与点号在调用处单独拒绝。 */
static BOOL ts_jsx_attr_name_ok(const char *s, size_t len)
{
    size_t i;
    int c;

    if (len == 0)
        return FALSE;
    c = (uint8_t)s[0];
    if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
          c == '_' || c == '$' || c >= 0x80))
        return FALSE;
    for (i = 1; i < len; i++) {
        c = (uint8_t)s[i];
        if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
              (c >= '0' && c <= '9') || c == '_' || c == '$' ||
              c == '-' || c >= 0x80))
            return FALSE;
    }
    return TRUE;
}

/* 在生成的实体表里二分查找；找不到返回 TS_JSX_ENTITY_NONE。 */
static uint32_t ts_jsx_lookup_entity(const char *name, size_t len)
{
    size_t lo = 0, hi = TS_JSX_ENTITY_COUNT;

    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        const char *candidate = ts_jsx_entity_names[mid];
        size_t candidate_len = strlen(candidate);
        size_t common = len < candidate_len ? len : candidate_len;
        int cmp = memcmp(name, candidate, common);

        if (cmp == 0)
            cmp = (len < candidate_len) ? -1 : (len > candidate_len ? 1 : 0);
        if (cmp == 0)
            return ts_jsx_entity_codes[mid];
        if (cmp < 0)
            hi = mid;
        else
            lo = mid + 1;
    }
    return TS_JSX_ENTITY_NONE;
}

/* 读取一个 HTML 实体，规则对齐 acorn-jsx 的 jsx_readEntity：
   - 从 '&' 之后最多看 10 个字符找 ';'；
   - '#' 开头：小写 'x' 是十六进制，否则十进制；空数字或非法字符算解析失败；
   - 其余按生成的 XHTML 1.0 表查，大小写敏感；
   - 解析失败时只输出 '&'，后续字符按普通文本继续。
   数值实体按 String.fromCharCode 语义截到 16 位（>0xFFFF 回绕）。
   返回消费到的位置。 */
static const uint8_t *ts_jsx_read_entity(JSContext *ctx, TSBuf *out,
                                          const uint8_t *p, const uint8_t *end)
{
    const uint8_t *q = p + 1;
    const uint8_t *name;
    size_t len;

    while (q < end && (size_t)(q - (p + 1)) < 10) {
        if (*q == ';')
            break;
        q++;
    }
    if (q >= end || *q != ';' || (size_t)(q - (p + 1)) >= 10) {
        /* 10 个字符内没有 ';'：acorn 只回退到 '&' 之后。 */
        ts_buf_putc(ctx, out, '&');
        return p + 1;
    }
    name = p + 1;
    len = (size_t)(q - name);
    if (len > 0 && name[0] == '#') {
        uint32_t value = 0;
        BOOL ok = FALSE;

        if (len >= 2 && name[1] == 'x') {
            size_t i;
            if (len > 2) {
                ok = TRUE;
                for (i = 2; i < len; i++) {
                    int c = name[i];
                    int d;
                    if (c >= '0' && c <= '9')
                        d = c - '0';
                    else if (c >= 'a' && c <= 'f')
                        d = c - 'a' + 10;
                    else if (c >= 'A' && c <= 'F')
                        d = c - 'A' + 10;
                    else {
                        ok = FALSE;
                        break;
                    }
                    value = value * 16 + (uint32_t)d;
                }
            }
        } else if (len > 1) {
            size_t i;
            ok = TRUE;
            for (i = 1; i < len; i++) {
                int c = name[i];
                if (c < '0' || c > '9') {
                    ok = FALSE;
                    break;
                }
                value = value * 10 + (uint32_t)(c - '0');
            }
        }
        if (ok) {
            ts_buf_put_utf8(ctx, out, value & 0xFFFF);
            return q + 1;
        }
    } else {
        uint32_t code = ts_jsx_lookup_entity((const char *)name, len);
        if (code != TS_JSX_ENTITY_NONE) {
            ts_buf_put_utf8(ctx, out, code);
            return q + 1;
        }
    }
    ts_buf_putc(ctx, out, '&');
    return p + 1;
}

/* 把已经解完实体的文本按 module-transform.js 的 cleanJsxText 裁剪：
   行首行尾空白去掉（首行前导、末行尾随除外），空行去掉，行间并成一个
   空格；制表符换成空格。换行按 \r\n、\r、\n 切分。
   cleanJsxText 只在 i !== lastNonEmpty 时补空格；所有非空行都排在最后
   一个非空行之前，所以“非空行之间补一个空格”与它等价，不需要先算
   lastNonEmpty。 */
static void ts_jsx_clean_text(JSContext *ctx, TSBuf *out, const char *buf, size_t len)
{
    size_t pos = 0, line_no = 0;
    BOOL emitted = FALSE;

    for (;;) {
        size_t end = pos, a, b, i;
        BOOL first, last;

        while (end < len && buf[end] != '\r' && buf[end] != '\n')
            end++;
        first = (line_no == 0);
        last = (end >= len);
        a = pos;
        b = end;
        if (!first) {
            while (a < b && (buf[a] == ' ' || buf[a] == '\t'))
                a++;
        }
        if (!last) {
            while (b > a && (buf[b - 1] == ' ' || buf[b - 1] == '\t'))
                b--;
        }
        if (a < b) {
            if (emitted && !out->failed)
                ts_buf_putc(ctx, out, ' ');
            for (i = a; i < b && !out->failed; i++)
                ts_buf_putc(ctx, out, buf[i] == '\t' ? ' ' : buf[i]);
            emitted = TRUE;
        }
        if (end >= len)
            break;
        pos = end + ((buf[end] == '\r' && end + 1 < len && buf[end + 1] == '\n') ? 2 : 1);
        line_no++;
    }
}

/* 一段 JSX 文本：先解实体，再按 cleanJsxText 裁剪。裸的 '>' 与 '}'
   在 acorn-jsx 里是错误，这里在扫描时按同样的文案报错；它们不会出现在
   实体名里（实体名遇到 ';' 才结束，失败时只回退 '&'）。 */
static __exception int ts_jsx_text(JSParseState *s, TSBuf *out,
                                   const uint8_t *start, const uint8_t *end)
{
    const uint8_t *p = start;
    TSBuf decoded;

    ts_buf_init(&decoded);
    while (p < end) {
        if (*p == '&') {
            p = ts_jsx_read_entity(s->ctx, &decoded, p, end);
            continue;
        }
        if (*p == '>') {
            ts_buf_free(s->ctx, &decoded);
            return ts_jsx_error(s, p, "Unexpected token `>`. Did you mean `&gt;` or `{\">\"}`?");
        }
        if (*p == '}') {
            ts_buf_free(s->ctx, &decoded);
            return ts_jsx_error(s, p, "Unexpected token `}`. Did you mean `&rbrace;` or `{\"}\"}`?");
        }
        ts_buf_putc(s->ctx, &decoded, *p);
        p++;
    }
    if (decoded.failed) {
        ts_buf_free(s->ctx, &decoded);
        out->failed = TRUE;
        return -1;
    }
    ts_jsx_clean_text(s->ctx, out, decoded.buf ? decoded.buf : "", decoded.len);
    if (decoded.failed || out->failed) {
        ts_buf_free(s->ctx, &decoded);
        out->failed = TRUE;
        return -1;
    }
    ts_buf_free(s->ctx, &decoded);
    return 0;
}

/* 引号属性值：解实体，其余字节原样保留（acorn 的 jsx_readString 允许
   换行，也不处理反斜杠转义）。 */
static void ts_jsx_attr_string(JSContext *ctx, TSBuf *out,
                               const uint8_t *start, const uint8_t *end)
{
    const uint8_t *p = start;
    while (p < end) {
        if (*p == '&')
            p = ts_jsx_read_entity(ctx, out, p, end);
        else
            ts_buf_putc(ctx, out, *p++);
    }
}

static __exception int ts_jsx_emit_buf(JSParseState *s, TSBuf *b)
{
    if (b->failed)
        return -1;
    return ts_emit_string(s, b->buf ? b->buf : "", b->len);
}

/* 把 *pp 处的字节（必须是 '{'）交给真正的解析器，生成一个赋值表达式，
   再从 '}' 之后继续原始扫描。大括号里只有空白/注释时把 *pempty 置为真。 */
static __exception int ts_jsx_embedded_expr(JSParseState *s, const uint8_t **pp,
                                            BOOL *pempty, BOOL allow_spread)
{
    s->buf_ptr = *pp + 1;
    if (next_token(s))
        return -1;
    if (s->token.val == '}') {
        *pempty = TRUE;
        *pp = s->buf_ptr;
        return 0;
    }
    if (allow_spread && s->token.val == TOK_ELLIPSIS) {
        if (next_token(s))
            return -1;
        if (s->token.val == '}') {
            /* acorn 对 `{...}` 空 spread 报 Unexpected token，位置指向 '}'。 */
            return js_parse_error_pos(s, s->token.ptr, "Unexpected token");
        }
    }
    if (js_parse_assign_expr(s))
        return -1;
    if (s->token.val != '}') {
        /* acorn-jsx 的 jsx_parseExpressionContainer 用 expect(tt.braceR)。 */
        return js_parse_error(s, "expected '}'");
    }
    *pempty = FALSE;
    *pp = s->buf_ptr;
    return 0;
}

static __exception int ts_jsx_element(JSParseState *s, const uint8_t **pp,
                                      int depth);

/* 子节点，直到匹配的闭合标签。每个子节点在栈上留一个值；返回个数，失败返回 -1。 */
static int ts_jsx_children(JSParseState *s, const uint8_t **pp,
                           const char *name, size_t name_len, int depth)
{
    const uint8_t *p = *pp;
    const uint8_t *end = s->buf_end;
    int count = 0;

    for (;;) {
        if (p >= end)
            return ts_jsx_error(s, p, "unterminated JSX element");
        if (p[0] == '<') {
            /* acorn 在 '<' 与 '/' 之间允许空白/注释。 */
            const uint8_t *r = ts_jsx_skip_space(p + 1, end);
            if (r < end && *r == '/') {
                const uint8_t *q = ts_jsx_skip_space(r + 1, end);
                const uint8_t *nstart = q;
                while (q < end && ts_jsx_name_char(*q))
                    q++;
                if (name_len != (size_t)(q - nstart) ||
                    (name_len && memcmp(nstart, name, name_len) != 0))
                    return ts_jsx_error(s, p, "mismatched JSX closing tag");
                q = ts_jsx_skip_space(q, end);
                if (q >= end || *q != '>')
                    return ts_jsx_error(s, q, "expecting '>' in JSX closing tag");
                *pp = q + 1;
                return count;
            }
            if (ts_jsx_element(s, &p, depth + 1))
                return -1;
            count++;
            continue;
        }
        if (p[0] == '{') {
            BOOL empty;
            if (ts_jsx_embedded_expr(s, &p, &empty, FALSE))
                return -1;
            if (!empty)
                count++;
            continue;
        }
        {
            const uint8_t *start = p;
            TSBuf text;
            while (p < end && *p != '<' && *p != '{')
                p++;
            ts_buf_init(&text);
            if (ts_jsx_text(s, &text, start, p))
                return -1;
            if (text.len == 0) {
                ts_buf_free(s->ctx, &text);
                continue;
            }
            if (ts_jsx_emit_buf(s, &text))
                return -1;
            ts_buf_free(s->ctx, &text);
            count++;
        }
    }
}

/* 属性，在栈上留一个值：props 对象，或 null（没有属性时）。 */
static __exception int ts_jsx_props(JSParseState *s, const uint8_t **pp, int depth)
{
    const uint8_t *p = *pp;
    const uint8_t *end = s->buf_end;
    BOOL any;

    p = ts_jsx_skip_space(p, end);
    any = (p < end && *p != '>' && *p != '/');
    if (!any) {
        emit_op(s, OP_null);
        *pp = p;
        return 0;
    }
    emit_op(s, OP_object);

    for (;;) {
        p = ts_jsx_skip_space(p, end);
        if (p >= end)
            return ts_jsx_error(s, p, "unterminated JSX attributes");
        if (*p == '>' || *p == '/')
            break;
        if (*p == '{') {
            /* {...spread}：acorn 接受；空的大括号在 expect(ellipsis) 处报错。 */
            const uint8_t *brace = p;
            BOOL empty;
            if (ts_jsx_embedded_expr(s, &p, &empty, TRUE))
                return -1;
            if (empty)
                return ts_jsx_error(s, brace, "Expected '...'");
            emit_op(s, OP_null);        /* 占位 excludeList */
            emit_op(s, OP_copy_data_properties);
            emit_u8(s, 2 | (1 << 2) | (0 << 5));
            emit_op(s, OP_drop);        /* excludeList */
            emit_op(s, OP_drop);        /* source */
            continue;
        }
        {
            const uint8_t *nstart = p;
            JSAtom name;
            int ret;
            while (p < end && ts_jsx_name_char(*p))
                p++;
            if (p == nstart)
                return ts_jsx_error(s, p, "invalid JSX attribute name");
            {
                size_t nlen = (size_t)(p - nstart);
                size_t i;
                BOOL has_colon = FALSE, has_dot = FALSE;
                for (i = 0; i < nlen; i++) {
                    if (nstart[i] == ':')
                        has_colon = TRUE;
                    else if (nstart[i] == '.')
                        has_dot = TRUE;
                }
                if (has_colon)
                    return ts_jsx_error(s, nstart, "JSX namespaced attributes are not supported");
                /* 点号属性：acorn 读完标识符后在 '.' 处报 Unexpected token。 */
                if (has_dot) {
                    for (i = 0; i < nlen; i++)
                        if (nstart[i] == '.')
                            return js_parse_error_pos(s, nstart + i, "Unexpected token");
                }
                /* 数字开头：acorn 先按数字字面量读，数字后紧跟标识符字符时
                   在该字符处报 Identifier directly after number；其余情况
                   数字本身不是属性名，报 Unexpected token。 */
                if (nstart[0] >= '0' && nstart[0] <= '9') {
                    size_t k = 0;
                    if (nlen >= 2 && nstart[0] == '0' &&
                        (nstart[1] == 'x' || nstart[1] == 'X')) {
                        k = 2;
                        while (k < nlen &&
                               ((nstart[k] >= '0' && nstart[k] <= '9') ||
                                (nstart[k] >= 'a' && nstart[k] <= 'f') ||
                                (nstart[k] >= 'A' && nstart[k] <= 'F')))
                            k++;
                    } else if (nlen >= 2 && nstart[0] == '0' &&
                               (nstart[1] == 'o' || nstart[1] == 'O')) {
                        k = 2;
                        while (k < nlen && nstart[k] >= '0' && nstart[k] <= '7')
                            k++;
                    } else if (nlen >= 2 && nstart[0] == '0' &&
                               (nstart[1] == 'b' || nstart[1] == 'B')) {
                        k = 2;
                        while (k < nlen && (nstart[k] == '0' || nstart[k] == '1'))
                            k++;
                    } else {
                        while (k < nlen && nstart[k] >= '0' && nstart[k] <= '9')
                            k++;
                        if (k < nlen && nstart[k] == '.') {
                            k++;
                            while (k < nlen && nstart[k] >= '0' && nstart[k] <= '9')
                                k++;
                        }
                        if (k < nlen && (nstart[k] == 'e' || nstart[k] == 'E')) {
                            k++;
                            if (k < nlen && (nstart[k] == '+' || nstart[k] == '-'))
                                k++;
                            while (k < nlen && nstart[k] >= '0' && nstart[k] <= '9')
                                k++;
                        }
                    }
                    if (k < nlen &&
                        ((nstart[k] >= 'a' && nstart[k] <= 'z') ||
                         (nstart[k] >= 'A' && nstart[k] <= 'Z') ||
                         nstart[k] == '_' || nstart[k] == '$'))
                        return js_parse_error_pos(s, nstart + k,
                                                  "Identifier directly after number");
                    return js_parse_error_pos(s, nstart, "Unexpected token");
                }
                if (!ts_jsx_attr_name_ok((const char *)nstart, nlen))
                    return ts_jsx_error(s, nstart, "invalid JSX attribute name");
            }
            name = JS_NewAtomLen(s->ctx, (const char *)nstart, p - nstart);
            if (name == JS_ATOM_NULL)
                return -1;
            p = ts_jsx_skip_space(p, end);
            if (p >= end || *p != '=') {
                emit_op(s, OP_push_true);        /* 无值属性 */
            } else {
                p++;
                p = ts_jsx_skip_space(p, end);
                if (p < end && (*p == '"' || *p == '\'')) {
                    const uint8_t *qstart = p;
                    int quote = *p++;
                    const uint8_t *vstart = p;
                    TSBuf val;
                    while (p < end && *p != quote)
                        p++;
                    if (p >= end) {
                        JS_FreeAtom(s->ctx, name);
                        /* acorn 的 jsx_readString 在 this.start（开引号处）报错。 */
                        return ts_jsx_error(s, qstart, "Unterminated string constant");
                    }
                    ts_buf_init(&val);
                    ts_jsx_attr_string(s->ctx, &val, vstart, p);
                    p++;                    /* 跳过收尾引号 */
                    ret = ts_jsx_emit_buf(s, &val);
                    ts_buf_free(s->ctx, &val);
                    if (ret) {
                        JS_FreeAtom(s->ctx, name);
                        return -1;
                    }
                } else if (p < end && *p == '{') {
                    const uint8_t *brace = p;
                    BOOL empty;
                    if (ts_jsx_embedded_expr(s, &p, &empty, FALSE)) {
                        JS_FreeAtom(s->ctx, name);
                        return -1;
                    }
                    if (empty) {
                        JS_FreeAtom(s->ctx, name);
                        return ts_jsx_error(s, brace,
                                            "JSX attributes must only be assigned a non-empty expression");
                    }
                } else if (p < end && *p == '<') {
                    if (ts_jsx_element(s, &p, depth + 1)) {
                        JS_FreeAtom(s->ctx, name);
                        return -1;
                    }
                } else {
                    JS_FreeAtom(s->ctx, name);
                    return ts_jsx_error(s, p,
                                        "JSX value should be either an expression or a quoted JSX text");
                }
            }
            emit_op(s, OP_define_field);
            emit_atom(s, name);
            JS_FreeAtom(s->ctx, name);
        }
    }
    *pp = p;
    return 0;
}

/* 简单标签必须是大写开头的 JS 标识符；成员标签是表达式，每段必须是
   JS 标识符（首段允许小写）；含 ':' 的命名空间标签由宿主拒绝。
   错误文案与 module-transform.js 一致。 */
static __exception int ts_jsx_emit_tag(JSParseState *s, const uint8_t *nstart, size_t len)
{
    size_t i;
    BOOL has_dot = FALSE, has_colon = FALSE;

    if (len == 0)
        return ts_jsx_error(s, nstart, "invalid JSX tag name");
    for (i = 0; i < len; i++) {
        if (nstart[i] == '.')
            has_dot = TRUE;
        else if (nstart[i] == ':')
            has_colon = TRUE;
    }
    if (has_colon)
        return ts_jsx_error(s, nstart, "JSX tag must be an identifier or a member expression");
    if (!has_dot) {
        if (!ts_jsx_host_identifier((const char *)nstart, len) ||
            !(nstart[0] >= 'A' && nstart[0] <= 'Z'))
            return js_parse_error_pos(s, nstart,
                                      "JSX tag '%.*s' is not a component; import it from '@widget-script/…'",
                                      (int)len, (const char *)nstart);
        {
            JSAtom atom = JS_NewAtomLen(s->ctx, (const char *)nstart, len);
            if (atom == JS_ATOM_NULL)
                return -1;
            ts_emit_get_var(s, atom);
            JS_FreeAtom(s->ctx, atom);
        }
        return 0;
    }

    /* `Foo` 或 `Foo.Bar.Baz`：逐段取变量/字段。 */
    {
        size_t start = 0, k = 0;
        BOOL first = TRUE;
        while (k <= len) {
            if (k == len || nstart[k] == '.') {
                size_t part_len = k - start;
                const uint8_t *part = nstart + start;
                JSAtom atom;
                if (!ts_jsx_host_identifier((const char *)part, part_len))
                    return js_parse_error_pos(s, part,
                                              "JSX tag '%.*s' is not a component; import it from '@widget-script/…'",
                                              (int)part_len, (const char *)part);
                atom = JS_NewAtomLen(s->ctx, (const char *)part, part_len);
                if (atom == JS_ATOM_NULL)
                    return -1;
                if (first) {
                    ts_emit_get_var(s, atom);
                    first = FALSE;
                } else {
                    emit_op(s, OP_get_field);
                    emit_atom(s, atom);
                }
                JS_FreeAtom(s->ctx, atom);
                start = k + 1;
            }
            k++;
        }
    }
    return 0;
}

/* *pp 指向 '<'。生成 FACTORY(tag, props, ...children)，并把 *pp 移到元素之后。
   Fragment 直接发数组（与宿主 acorn 的输出一致）。 */
static __exception int ts_jsx_element(JSParseState *s, const uint8_t **pp,
                                      int depth)
{
    const uint8_t *p = *pp;
    const uint8_t *end = s->buf_end;
    JSAtom factory;
    const uint8_t *nstart;
    size_t name_len;
    int children, argc = 2;

    if (depth > TS_JSX_MAX_DEPTH)
        return ts_jsx_error(s, p, "JSX nested too deeply");
    if (p >= end || *p != '<')
        return ts_jsx_error(s, p, "expecting JSX element");
    p = ts_jsx_skip_space(p + 1, end);

    if (p < end && *p == '>') {
        /* <>...</>：Fragment 发数组，不再调用 __wsFragment。 */
        p++;
        children = ts_jsx_children(s, &p, NULL, 0, depth);
        if (children < 0)
            return -1;
        if (children > 65535)
            return ts_jsx_error(s, p, "too many JSX children");
        emit_op(s, OP_array_from);
        emit_u16(s, children);
        *pp = p;
        return 0;
    }

    nstart = p;
    while (p < end && ts_jsx_name_char(*p))
        p++;
    name_len = (size_t)(p - nstart);
    if (name_len == 0)
        return ts_jsx_error(s, p, "invalid JSX tag name");

    factory = JS_NewAtom(s->ctx, TS_JSX_FACTORY);
    if (factory == JS_ATOM_NULL)
        return -1;
    ts_emit_get_var(s, factory);
    JS_FreeAtom(s->ctx, factory);

    if (ts_jsx_emit_tag(s, nstart, name_len))
        return -1;

    if (ts_jsx_props(s, &p, depth))
        return -1;

    if (p + 1 < end && p[0] == '/' && p[1] == '>') {
        p += 2;
        goto emit_call;
    }
    if (p >= end || *p != '>')
        return ts_jsx_error(s, p, "expecting '>' in JSX element");
    p++;
    children = ts_jsx_children(s, &p, (const char *)nstart, name_len, depth);
    if (children < 0)
        return -1;
    argc += children;

 emit_call:
    if (argc > 65535)
        return ts_jsx_error(s, p, "too many JSX children");
    emit_op(s, OP_call);
    emit_u16(s, argc);
    *pp = p;
    return 0;
}

/* js_parse_postfix_expr 的入口：当前 token 是 '<' 且 JSX 已启用，开始一个元素。 */
static __exception int ts_parse_jsx(JSParseState *s)
{
    const uint8_t *p = s->token.ptr;

    if (ts_jsx_element(s, &p, 0))
        return -1;
    s->buf_ptr = p;
    return next_token(s);
}

#!/usr/bin/env python3
"""
qr_art.py — QRコードの模様の中に「文字」を浮かび上がらせるジェネレータ

アイデア（3段構え）
  1. 自由ビットを作る … 本文の後ろに終端子(0000)を置くと、リーダーはそこで読むのをやめる。
     だからそれ以降のデータビットは「何を入れても中身が変わらない」自由変数になる。
  2. 線形代数で絵を描く … RS誤り訂正符号は GF(2) 上で線形。
     どのモジュール（データ部でもECC部でも）も「自由ビットのXOR + 定数」で書ける。
     描きたい絵のピクセルを優先度順に方程式として積み、ガウスの消去法で解く。
     マスクは「目標色 XOR マスク値」を解くことで実質的に打ち消す（マスクの減点ルールは無視して、
     8種類から一番キレイに描けるものを選ぶ）。
  3. 誤り訂正で遊ぶ … それでも合わなかったモジュールは、ブロックごとに
     訂正能力 floor(e/2) の一部だけ使って“わざと壊して”上書きする。
最後に実際にデコーダ(zxing-cpp / OpenCV)で読めるか確認して、読めた候補だけ出力する。

使い方:
  python3 qr_art.py --data "https://example.com" --text "猫" --version 10 -o out.png        # 中央ラベル
  python3 qr_art.py --data "https://example.com" --text "猫" --full --version 15 -o out.png # 全面
  python3 qr_art.py --data "https://example.com" --image cat.png --version 20 -o out.png    # 画像
  python3 qr_art.py --data "https://example.com" --emoji "😺" --halftone --color -o out.png  # カラー絵文字(推奨)
"""
import argparse
import random
import sys

from PIL import Image, ImageDraw, ImageFont

# ---------------------------------------------------------------- 規格テーブル
ECC_PER_BLOCK = {
    'L': (-1, 7, 10, 15, 20, 26, 18, 20, 24, 30, 18, 20, 24, 26, 30, 22, 24, 28, 30, 28, 28, 28, 28, 30, 30, 26, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30),
    'M': (-1, 10, 16, 26, 18, 24, 16, 18, 22, 22, 26, 30, 22, 22, 24, 24, 28, 28, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28),
    'Q': (-1, 13, 22, 18, 26, 18, 24, 18, 22, 20, 24, 28, 26, 24, 20, 30, 24, 28, 28, 26, 30, 28, 30, 30, 30, 30, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30),
    'H': (-1, 17, 28, 22, 16, 22, 28, 26, 26, 24, 28, 24, 28, 22, 24, 24, 30, 28, 28, 26, 28, 30, 24, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30),
}
NUM_BLOCKS = {
    'L': (-1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 6, 6, 6, 6, 7, 8, 8, 9, 9, 10, 12, 12, 12, 13, 14, 15, 16, 17, 18, 19, 19, 20, 21, 22, 24, 25),
    'M': (-1, 1, 1, 1, 2, 2, 4, 4, 4, 5, 5, 5, 8, 9, 9, 10, 10, 11, 13, 14, 16, 17, 17, 18, 20, 21, 23, 25, 26, 28, 29, 31, 33, 35, 37, 38, 40, 43, 45, 47, 49),
    'Q': (-1, 1, 1, 2, 2, 4, 4, 6, 6, 8, 8, 8, 10, 12, 16, 12, 17, 16, 18, 21, 20, 23, 23, 25, 27, 29, 34, 34, 35, 38, 40, 43, 45, 48, 51, 53, 56, 59, 62, 65, 68),
    'H': (-1, 1, 1, 2, 4, 4, 4, 5, 6, 8, 8, 11, 11, 16, 16, 18, 16, 19, 21, 25, 25, 25, 34, 30, 32, 35, 37, 40, 42, 45, 48, 51, 54, 57, 60, 63, 66, 70, 74, 77, 81),
}
ECL_FORMAT = {'L': 1, 'M': 0, 'Q': 3, 'H': 2}

MASKS = [
    lambda x, y: (x + y) % 2 == 0,
    lambda x, y: y % 2 == 0,
    lambda x, y: x % 3 == 0,
    lambda x, y: (x + y) % 3 == 0,
    lambda x, y: (x // 3 + y // 2) % 2 == 0,
    lambda x, y: x * y % 2 + x * y % 3 == 0,
    lambda x, y: (x * y % 2 + x * y % 3) % 2 == 0,
    lambda x, y: ((x + y) % 2 + x * y % 3) % 2 == 0,
]

# ---------------------------------------------------------------- GF(256) と RS
EXP = [0] * 512
LOG = [0] * 256
_v = 1
for _i in range(255):
    EXP[_i] = _v
    LOG[_v] = _i
    _v <<= 1
    if _v & 0x100:
        _v ^= 0x11D
for _i in range(255, 512):
    EXP[_i] = EXP[_i - 255]


def gmul(a, b):
    return 0 if a == 0 or b == 0 else EXP[LOG[a] + LOG[b]]


def rs_generator(n):
    g = [1]
    for i in range(n):
        ng = [0] * (len(g) + 1)
        for j, c in enumerate(g):
            ng[j] ^= c
            ng[j + 1] ^= gmul(c, EXP[i])
        g = ng
    return g


def rs_feed(rem, byte, gen):
    """LFSR に1バイト流し込む（剰余計算の1ステップ）"""
    f = byte ^ rem[0]
    rem = rem[1:] + [0]
    for j in range(len(rem)):
        rem[j] ^= gmul(gen[j + 1], f)
    return rem


def rs_remainder(data, gen):
    rem = [0] * (len(gen) - 1)
    for b in data:
        rem = rs_feed(rem, b, gen)
    return rem


# ---------------------------------------------------------------- レイアウト
def align_positions(ver):
    if ver == 1:
        return []
    n = ver // 7 + 2
    size = ver * 4 + 17
    step = (ver * 8 + n * 3 + 5) // (n * 4 - 4) * 2
    return sorted([size - 7 - i * step for i in range(n - 1)] + [6])


def raw_data_modules(ver):
    r = (16 * ver + 128) * ver + 64
    if ver >= 2:
        n = ver // 7 + 2
        r -= (25 * n - 10) * n - 55
        if ver >= 7:
            r -= 36
    return r


def format_bits(ecl, mask):
    data = ECL_FORMAT[ecl] << 3 | mask
    rem = data
    for _ in range(10):
        rem = (rem << 1) ^ ((rem >> 9) * 0x537)
    return (data << 10 | rem) ^ 0x5412


class Layout:
    def __init__(self, ver, ecl):
        self.ver, self.ecl = ver, ecl
        s = self.size = ver * 4 + 17
        self.mod = [[False] * s for _ in range(s)]
        self.isf = [[False] * s for _ in range(s)]
        for i in range(s):
            self._f(6, i, i % 2 == 0)
            self._f(i, 6, i % 2 == 0)
        for cx, cy in ((3, 3), (s - 4, 3), (3, s - 4)):
            for dy in range(-4, 5):
                for dx in range(-4, 5):
                    x, y = cx + dx, cy + dy
                    if 0 <= x < s and 0 <= y < s:
                        self._f(x, y, max(abs(dx), abs(dy)) not in (2, 4))
        ap = align_positions(ver)
        n = len(ap)
        for i in range(n):
            for j in range(n):
                if (i, j) in ((0, 0), (0, n - 1), (n - 1, 0)):
                    continue
                for dy in range(-2, 3):
                    for dx in range(-2, 3):
                        self._f(ap[i] + dx, ap[j] + dy, max(abs(dx), abs(dy)) != 1)
        self.draw_format(0)
        if ver >= 7:
            rem = ver
            for _ in range(12):
                rem = (rem << 1) ^ ((rem >> 11) * 0x1F25)
            bits = ver << 12 | rem
            for i in range(18):
                b = (bits >> i) & 1 == 1
                a, c = s - 11 + i % 3, i // 3
                self._f(a, c, b)
                self._f(c, a, b)
        # ジグザグ配置の座標列
        self.pos = []
        right = s - 1
        while right >= 1:
            if right == 6:
                right = 5
            for vert in range(s):
                for j in range(2):
                    x = right - j
                    upward = ((right + 1) & 2) == 0
                    y = s - 1 - vert if upward else vert
                    if not self.isf[y][x]:
                        self.pos.append((x, y))
            right -= 2
        assert len(self.pos) == raw_data_modules(ver)

    def _f(self, x, y, v):
        self.mod[y][x] = v
        self.isf[y][x] = True

    def draw_format(self, mask, grid=None):
        g = self.mod if grid is None else grid
        s = self.size
        bits = format_bits(self.ecl, mask)
        bit = lambda i: (bits >> i) & 1 == 1

        def put(x, y, v):
            g[y][x] = v
            self.isf[y][x] = True
        for i in range(6):
            put(8, i, bit(i))
        put(8, 7, bit(6))
        put(8, 8, bit(7))
        put(7, 8, bit(8))
        for i in range(9, 15):
            put(14 - i, 8, bit(i))
        for i in range(8):
            put(s - 1 - i, 8, bit(i))
        for i in range(8, 15):
            put(8, s - 15 + i, bit(i))
        put(8, s - 8, True)


# ---------------------------------------------------------------- 本体
class ArtQR:
    def __init__(self, data: bytes, ver: int, ecl: str):
        self.L = L = Layout(ver, ecl)
        self.ver, self.ecl = ver, ecl
        raw_cw = len(L.pos) // 8
        nb = NUM_BLOCKS[ecl][ver]
        e = self.e = ECC_PER_BLOCK[ecl][ver]
        short_len = raw_cw // nb
        n_short = nb - raw_cw % nb
        self.k = [short_len - e + (0 if b < n_short else 1) for b in range(nb)]
        D = sum(self.k)

        # 固定プレフィックス: バイトモード + 文字数 + 本文 + 終端子
        cc = 8 if ver <= 9 else 16
        bits = [0, 1, 0, 0] + [(len(data) >> i) & 1 for i in reversed(range(cc))]
        for byte in data:
            bits += [(byte >> i) & 1 for i in reversed(range(8))]
        bits += [0, 0, 0, 0]
        if len(bits) > D * 8:
            raise ValueError(f'データが長すぎ: {len(bits)} bit > 容量 {D*8} bit (version/ECLを上げて)')
        self.free_bits = D * 8 - len(bits)

        # インターリーブ順の符号語 → (block, index)
        order = []
        for i in range(max(self.k)):
            for b in range(nb):
                if i < self.k[b]:
                    order.append((b, i))
        for i in range(e):
            for b in range(nb):
                order.append((b, self.k[b] + i))

        # 各ブロックの各ビットを (vec, const) の線形式で表す
        gen = rs_generator(e)
        self.exprs = []          # exprs[b][(i, j)] = (vec, const)   j=0がMSB
        self.nvars = []
        g0 = 0
        for b in range(nb):
            kb = self.k[b]
            ex = {}
            var_of = {}
            fixed_bytes = [0] * kb
            for i in range(kb):
                for j in range(8):
                    G = (g0 + i) * 8 + j
                    if G < len(bits):
                        ex[(i, j)] = (0, bits[G])
                        fixed_bytes[i] |= bits[G] << (7 - j)
                    else:
                        v = len(var_of)
                        var_of[(i, j)] = v
                        ex[(i, j)] = (1 << v, 0)
            const_ecc = rs_remainder(fixed_bytes, gen)
            vecs = [[0] * 8 for _ in range(e)]
            # 単位ベクトルのECC: 位置iのビットjだけ1 → 後ろに(kb-1-i)個の0を流す
            for j in range(8):
                state = rs_feed([0] * e, 1 << (7 - j), gen)
                for i in range(kb - 1, -1, -1):
                    if (i, j) in var_of:
                        bitv = 1 << var_of[(i, j)]
                        for r in range(e):
                            byte = state[r]
                            if byte:
                                for jj in range(8):
                                    if byte >> (7 - jj) & 1:
                                        vecs[r][jj] |= bitv
                    state = rs_feed(state, 0, gen)
            for r in range(e):
                for jj in range(8):
                    ex[(kb + r, jj)] = (vecs[r][jj], const_ecc[r] >> (7 - jj) & 1)
            self.exprs.append(ex)
            self.nvars.append(len(var_of))
            g0 += kb

        # モジュール座標 → (block, i, j) / 余りビット
        self.cell = {}
        for c, (b, i) in enumerate(order):
            for j in range(8):
                self.cell[L.pos[c * 8 + j]] = (b, i, j)
        self.remainder_cells = L.pos[raw_cw * 8:]

    # --------------------------------------------------------------
    def render(self, target, weight, mask, budget, rng):
        """target[(x,y)] = 1(黒)/0(白) / weight[(x,y)] = 優先度。戻り値: (grid, score, info)"""
        mf = MASKS[mask]
        nb = len(self.k)
        bases = [dict() for _ in range(nb)]
        cells = sorted(target, key=lambda p: -weight[p])
        for p in cells:
            if p not in self.cell:
                continue
            b, i, j = self.cell[p]
            vec, const = self.exprs[b][(i, j)]
            want = target[p] ^ int(mf(*p)) ^ const   # マスクを打ち消す
            basis = bases[b]
            v, r = vec, want
            while v:
                low = v & -v
                if low in basis:
                    bv, br = basis[low]
                    v ^= bv
                    r ^= br
                else:
                    basis[low] = (v, r)
                    break
        # 解く（ピボット以外はランダム → 枠外が普通のQRっぽいノイズになる）
        sol = []
        for b in range(nb):
            x = 0
            piv = 0
            for p in bases[b]:
                piv |= p
            for v in range(self.nvars[b]):
                if not (piv >> v) & 1 and rng.random() < 0.5:
                    x |= 1 << v
            for p in sorted(bases[b], reverse=True):
                v, r = bases[b][p]
                if r ^ ((v ^ p) & x).bit_count() & 1:
                    x |= p
            sol.append(x)

        L = self.L
        s = L.size
        grid = [row[:] for row in L.mod]
        for (x, y), (b, i, j) in self.cell.items():
            vec, const = self.exprs[b][(i, j)]
            bit = ((vec & sol[b]).bit_count() & 1) ^ const
            grid[y][x] = bool(bit ^ mf(x, y))
        for (x, y) in self.remainder_cells:   # 余りビットは誰も読まないので直接描く
            grid[y][x] = bool(target[(x, y)]) if (x, y) in target else bool(rng.random() < .5)
        L.draw_format(mask, grid)

        # 誤り訂正バジェットで、合わなかった符号語をわざと上書き
        bad = {}
        for p, t in target.items():
            if p in self.cell and grid[p[1]][p[0]] != bool(t):
                b, i, _ = self.cell[p]
                bad.setdefault(b, {}).setdefault(i, []).append(p)
        limit = int((self.e // 2) * budget)
        forced = 0
        for b, cws in bad.items():
            ranked = sorted(cws.items(), key=lambda kv: -sum(weight[p] for p in kv[1]))
            for i, ps in ranked[:limit]:
                for (x, y) in ps:
                    grid[y][x] = bool(target[(x, y)])
                forced += 1
        score = sum(weight[p] for p, t in target.items() if grid[p[1]][p[0]] == bool(t))
        total = sum(weight.values())
        miss = sum(1 for p, t in target.items() if grid[p[1]][p[0]] != bool(t))
        return grid, score / total, dict(mask=mask, miss=miss, forced=forced)


# ---------------------------------------------------------------- 文字 → ターゲット
def find_font(path=None):
    cands = [path] if path else []
    cands += ['/usr/share/fonts/opentype/noto/NotoSansCJK-Bold.ttc',
              '/usr/share/fonts/google-noto-cjk/NotoSansCJK-Bold.ttc',  # Fedora
              '/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf']
    for c in cands:
        try:
            return ImageFont.truetype(c, 200)
        except (OSError, TypeError):
            pass
    return ImageFont.load_default(200)


def make_target(L, text, font, invert=False, pad=1):
    """中央帯に文字ラベルを置く。target: (x,y)->0/1, weight: 優先度"""
    s = L.size
    x0, x1 = 7, s - 1                 # 左のタイミングパターン(x=6)の右から
    y0, y1 = 9, s - 9                 # ファインダーを避ける
    bw = x1 - x0 - 2 * pad
    bh_max = y1 - y0 - 2 * pad
    up = 12                           # 1モジュール=12pxで描いて縮める
    l, t, r, b = font.getbbox(text)
    tw, th = r - l, b - t
    sc = min(bw * up / tw, bh_max * up / th)
    W, H = max(1, round(tw * sc / up)), max(1, round(th * sc / up))
    img = Image.new('L', (int(tw) + 4, int(th) + 4), 0)
    ImageDraw.Draw(img).text((2 - l, 2 - t), text, font=font, fill=255)
    small = img.resize((W, H), Image.BOX)
    bx = x0 + pad + (bw - W) // 2
    by = (s - H) // 2
    ink = {}
    for yy in range(H):
        for xx in range(W):
            ink[(bx + xx, by + yy)] = small.getpixel((xx, yy)) >= 128
    target, weight = {}, {}
    for y in range(by - pad, by + H + pad):
        for x in range(bx - pad, bx + W + pad):
            if L.isf[y][x]:
                continue
            on = ink.get((x, y), False)
            target[(x, y)] = int(on != invert)
            edge = any(ink.get((x + dx, y + dy), False) != on
                       for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)))
            weight[(x, y)] = (3.0 if edge else 2.0 if on else 1.0) + random.random() * 0.1
    return target, weight


def render_text_gray(text, font, W, H):
    """文字を W×H モジュールに収まるよう描いて、0〜255(255=インク)の濃度マップを返す"""
    up = 12
    l, t, r, b = font.getbbox(text)
    tw, th = r - l, b - t
    sc = min(W * up / tw, H * up / th)
    w, h = max(1, round(tw * sc / up)), max(1, round(th * sc / up))
    img = Image.new('L', (int(tw) + 4, int(th) + 4), 0)
    ImageDraw.Draw(img).text((2 - l, 2 - t), text, font=font, fill=255)
    small = img.resize((w, h), Image.BOX)
    canvas = Image.new('L', (W, H), 0)
    canvas.paste(small, ((W - w) // 2, (H - h) // 2))
    return canvas


def make_target_full(L, gray, invert=False, edge_w=3.0, ink_w=2.0, bg_w=1.0):
    """全面モード: gray は size×size の濃度マップ(255=黒くしたい)。
    輪郭 > 文字の中身 > 背景 の順に優先して、描ききれない分はノイズとして散らす。"""
    s = L.size
    ink = [[gray.getpixel((x, y)) >= 128 for x in range(s)] for y in range(s)]
    target, weight = {}, {}
    for y in range(s):
        for x in range(s):
            if L.isf[y][x]:
                continue
            on = ink[y][x]
            target[(x, y)] = int(on != invert)
            edge = any(0 <= x + dx < s and 0 <= y + dy < s and ink[y + dy][x + dx] != on
                       for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)))
            # 濃度が中間(=元画像でも曖昧)なところは優先度を下げる
            conf = abs(gray.getpixel((x, y)) - 128) / 128
            weight[(x, y)] = (edge_w if edge else ink_w if on else bg_w) * (0.5 + 0.5 * conf) \
                + random.random() * 0.05
    return target, weight


def load_image_gray(path, s, dither=False):
    """画像を size×size に縮めて、暗いところ=255 の濃度マップにする"""
    img = Image.open(path).convert('L').resize((s, s), Image.LANCZOS)
    if dither:
        img = img.convert('1').convert('L')    # Floyd–Steinberg
    return img.point(lambda v: 255 - v)


def to_image(grid, scale=10, quiet=4):
    s = len(grid)
    n = (s + 2 * quiet) * scale
    img = Image.new('1', (n, n), 1)
    d = ImageDraw.Draw(img)
    for y in range(s):
        for x in range(s):
            if grid[y][x]:
                X, Y = (x + quiet) * scale, (y + quiet) * scale
                d.rectangle([X, Y, X + scale - 1, Y + scale - 1], fill=0)
    return img


def to_halftone(grid, L, hi, scale=12, center=0.34, margin=0.15, quiet=4):
    """ハーフトーン描画: 1モジュールを3×3に割って、まわり8マスで絵(3倍解像度)を描き、
    中心の正方形だけQRの本当の値にする。機能パターンは普通に塗る。
    ボケても読めるように「モジュール全体の平均の濃さ」が正しい側に margin 以上寄るまで
    中心の正方形を大きくする（絵と食い違うモジュールだけ自動で太る）。
    hi: (3*size)×(3*size) の濃度マップ(255=黒)"""
    s = len(grid)
    n = (s + 2 * quiet) * scale
    img = Image.new('L', (n, n), 255)
    px = img.load()
    sub = scale / 3
    c_min = max(1, round(scale * center))
    for y in range(s):
        for x in range(s):
            X, Y = (x + quiet) * scale, (y + quiet) * scale
            want = bool(grid[y][x])
            if L.isf[y][x]:
                v = 0 if want else 255
                for dy in range(scale):
                    for dx in range(scale):
                        px[X + dx, Y + dy] = v
                continue
            cell = [[hi.getpixel((x * 3 + int(dx // sub), y * 3 + int(dy // sub))) >= 128
                     for dx in range(scale)] for dy in range(scale)]
            c = c_min
            while True:
                c0 = (scale - c) // 2
                dark = sum(want if (c0 <= dx < c0 + c and c0 <= dy < c0 + c) else cell[dy][dx]
                           for dy in range(scale) for dx in range(scale)) / scale ** 2
                ok = dark >= 0.5 + margin if want else dark <= 0.5 - margin
                if ok or c >= scale:
                    break
                c += 1
            for dy in range(scale):
                for dx in range(scale):
                    inside = c0 <= dx < c0 + c and c0 <= dy < c0 + c
                    d = want if inside else cell[dy][dx]
                    px[X + dx, Y + dy] = 0 if d else 255
    return img


EMOJI_FONT = ['/usr/share/fonts/truetype/noto/NotoColorEmoji.ttf',
              '/usr/share/fonts/google-noto-color-emoji-fonts/NotoColorEmoji.ttf']  # Fedora


def render_emoji_rgb(emoji, size):
    """カラー絵文字を size×size のRGB(白背景)にする。Noto Color Emoji は109pxのビットマップ"""
    for p in EMOJI_FONT:
        try:
            f = ImageFont.truetype(p, 109)
            break
        except OSError:
            f = None
    if f is None:
        sys.exit('Noto Color Emoji が見つからない (Fedora: sudo dnf install google-noto-color-emoji-fonts)')
    l, t, r, b = f.getbbox(emoji)
    img = Image.new('RGBA', (r - l + 8, b - t + 8), (255, 255, 255, 0))
    ImageDraw.Draw(img).text((4 - l, 4 - t), emoji, font=f, embedded_color=True)
    img = img.crop(img.getbbox())
    w, h = img.size
    k = size / max(w, h)
    img = img.resize((max(1, round(w * k)), max(1, round(h * k))), Image.LANCZOS)
    out = Image.new('RGB', (size, size), (255, 255, 255))
    out.paste(img, ((size - img.width) // 2, (size - img.height) // 2), img)
    return out


def rgb_to_ink(img):
    """RGB → 濃度マップ(255=黒)。明るさ Y = 0.299R + 0.587G + 0.114B"""
    return img.convert('L').point(lambda v: 255 - v)


def to_halftone_color(grid, L, hi_rgb, scale=12, center=0.34, dark_max=95, light_min=175,
                      margin=0.15, quiet=4):
    """カラー版ハーフトーン。色相はそのままで「明るさ」だけ動かす:
    黒モジュールのまわり8マスは明るさを dark_max 以下に暗く、
    白モジュールのまわりは light_min 以上に明るくする。中心は純粋な白黒。
    さらに白黒版と同じく、モジュール平均の暗さが 0.5±margin を超えるまで中心を広げる。"""
    s = len(grid)
    n = (s + 2 * quiet) * scale
    img = Image.new('RGB', (n, n), (255, 255, 255))
    px = img.load()
    sub = scale / 3
    c_min = max(1, round(scale * center))

    def adjust(rgb, want_dark):
        r, g, b = rgb
        y = 0.299 * r + 0.587 * g + 0.114 * b
        if want_dark and y > dark_max:
            k = dark_max / y
            return (int(r * k), int(g * k), int(b * k))
        if not want_dark and y < light_min:
            k = (255 - light_min) / (255 - y)
            return tuple(int(255 - (255 - v) * k) for v in (r, g, b))
        return (r, g, b)
    lum = lambda c: 1 - (0.299 * c[0] + 0.587 * c[1] + 0.114 * c[2]) / 255
    for y in range(s):
        for x in range(s):
            X, Y = (x + quiet) * scale, (y + quiet) * scale
            want = bool(grid[y][x])
            if L.isf[y][x]:
                v = (0, 0, 0) if want else (255, 255, 255)
                for dy in range(scale):
                    for dx in range(scale):
                        px[X + dx, Y + dy] = v
                continue
            cols = [[adjust(hi_rgb.getpixel((x * 3 + i, y * 3 + j)), want) for i in range(3)] for j in range(3)]
            cell = [[cols[int(dy // sub)][int(dx // sub)] for dx in range(scale)] for dy in range(scale)]
            c = c_min
            while True:
                c0 = (scale - c) // 2
                dark = sum(float(want) if (c0 <= dx < c0 + c and c0 <= dy < c0 + c) else lum(cell[dy][dx])
                           for dy in range(scale) for dx in range(scale)) / scale ** 2
                if (dark >= 0.5 + margin if want else dark <= 0.5 - margin) or c >= scale:
                    break
                c += 1
            for dy in range(scale):
                for dx in range(scale):
                    if c0 <= dx < c0 + c and c0 <= dy < c0 + c:
                        px[X + dx, Y + dy] = (0, 0, 0) if want else (255, 255, 255)
                    else:
                        px[X + dx, Y + dy] = cell[dy][dx]
    return img

def robust_ok(img, module_px):
    """撮影っぽい劣化(縮小/ボケ/回転/JPEG/台形/低コントラスト)を全部かけても読めるか"""
    try:
        import io
        import cv2
        import numpy as np
        import zxingcpp
        from PIL import ImageFilter
    except ImportError:
        return True
    g = img.convert('L')
    W = g.width
    tests = [g.resize((int(W * p / module_px),) * 2, Image.BILINEAR) for p in (5, 3)]
    tests.append(g.filter(ImageFilter.GaussianBlur(module_px / 3)))
    tests.append(g.rotate(12, expand=True, fillcolor=255))
    b = io.BytesIO()
    g.resize((W // 3, W // 3)).save(b, 'JPEG', quality=40)
    tests.append(Image.open(b))
    a = np.array(g)
    h, w = a.shape
    M = cv2.getPerspectiveTransform(np.float32([[0, 0], [w, 0], [w, h], [0, h]]),
                                    np.float32([[w * .08, h * .05], [w * .95, 0], [w, h], [0, h * .93]]))
    tests.append(Image.fromarray(cv2.warpPerspective(a, M, (w, h), borderValue=255)))
    tests.append(g.point(lambda v: 70 + v * 0.45))
    return all(zxingcpp.read_barcodes(t) for t in tests)

# カラー版: 見た目重視 → 読み取り重視 の順に試す (暗い側の上限, 明るい側の下限, 中心の幅)
COLOR_PRESETS = [(95, 175, .45), (60, 210, .45), (40, 225, .5), (30, 230, .5), (0, 255, .5)]


def try_decode(img):
    """読めたデコーダ名のリストを返す"""
    ok = []
    big = img.convert('L')
    try:
        import zxingcpp
        r = zxingcpp.read_barcodes(big)
        if r:
            ok.append(('zxing', r[0].text))
    except ImportError:
        pass
    try:
        import cv2
        import numpy as np
        t, _, _ = cv2.QRCodeDetector().detectAndDecode(np.array(big))
        if t:
            ok.append(('opencv', t))
    except ImportError:
        pass
    return ok


def main():
    ap = argparse.ArgumentParser(description='QRコードに文字を描く')
    ap.add_argument('--data', required=True, help='QRに入れる中身(URLなど)')
    ap.add_argument('--text', help='模様として描く文字')
    ap.add_argument('--image', help='模様として描く画像(全面モード)')
    ap.add_argument('--full', action='store_true', help='文字をQR全面に描く(ノイズ混じりの大文字)')
    ap.add_argument('--dither', action='store_true', help='--image を誤差拡散で2値化')
    ap.add_argument('--emoji', help='模様として描く絵文字(全面モード)')
    ap.add_argument('--color', action='store_true', help='カラーで描く(--emoji/--image + --halftone)')
    ap.add_argument('--halftone', action='store_true', help='1モジュールを3×3に割って絵を3倍の細かさで描く')
    ap.add_argument('--center', type=float, default=0.45, help='ハーフトーン時の中心マスの最小幅(モジュール比)')
    ap.add_argument('--margin', type=float, default=0.25, help='ハーフトーン時、平均濃度を正しい側に寄せる量(大きいほど読みやすく絵は粗く)')
    ap.add_argument('--version', type=int, default=None, help='省略時: ハーフトーンは自動(v5以上で絵が描ける最小)、それ以外は6')
    ap.add_argument('--ecl', default='L', choices='LMQH')
    ap.add_argument('--budget', type=float, default=None, help='誤り訂正能力のうち絵に使う割合 0〜1 (既定: 通常0.5 / ハーフトーン0)')
    ap.add_argument('--invert', action='store_true', help='黒地に白文字')
    ap.add_argument('--font')
    ap.add_argument('--scale', type=int, default=12)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--no-robust', action='store_true', help='劣化テストを省略(普通に読めればOK)')
    ap.add_argument('-o', '--out', default='qr_art.png')
    a = ap.parse_args()
    if a.budget is None:
        a.budget = 0.0 if a.halftone else 0.5   # ハーフトーンは上書きしても見た目が変わらないので温存

    random.seed(a.seed)
    if a.version is None:
        if a.halftone:
            # 実機(Googleレンズ)テストで v4〜5 が安定、v6以上は不安定だった。
            # v5から始めて、自由ビットがデータ領域の半分以上になる最小のversionを選ぶ
            for v in range(5, 41):
                try:
                    q = ArtQR(a.data.encode('utf-8'), v, a.ecl)
                except ValueError:
                    continue
                if q.free_bits >= 0.5 * len(q.L.pos):
                    break
            a.version = v
            if v > 5:
                print(f'※ version {v} になった。URLを短くするとv5になって読み取りが安定するよ')
        else:
            a.version = 6
    q = ArtQR(a.data.encode('utf-8'), a.version, a.ecl)
    s_ = q.L.size
    rgb_hi = None
    if a.emoji or (a.image and a.color):
        rgb_hi = render_emoji_rgb(a.emoji, s_ * 3) if a.emoji else \
            Image.open(a.image).convert('RGB').resize((s_ * 3, s_ * 3), Image.LANCZOS)
        low = rgb_hi.resize((s_, s_), Image.BOX)
        target, weight = make_target_full(q.L, rgb_to_ink(low), a.invert)
    elif a.image:
        target, weight = make_target_full(q.L, load_image_gray(a.image, s_, a.dither), a.invert)
    elif a.text and a.full:
        target, weight = make_target_full(q.L, render_text_gray(a.text, find_font(a.font), s_, s_), a.invert)
    elif a.text:
        target, weight = make_target(q.L, a.text, find_font(a.font), a.invert)
    else:
        sys.exit('--text か --image か --emoji を指定してね')
    hi = None
    if a.halftone and rgb_hi is not None and not a.color:
        hi = rgb_to_ink(rgb_hi)
        if a.dither:
            hi = hi.point(lambda v: 255 - v).convert('1').convert('L').point(lambda v: 255 - v)
    elif a.halftone and rgb_hi is not None:
        hi = None
    elif a.halftone:
        if a.image:
            hi = load_image_gray(a.image, s_ * 3, a.dither)
        else:
            hi = render_text_gray(a.text, find_font(a.font), s_ * 3, s_ * 3)
        if a.invert:
            hi = hi.point(lambda v: 255 - v)
        if not (a.image or a.full or a.emoji):
            sys.exit('--halftone は --full か --image と一緒に使ってね')
    print(f'version {a.version}-{a.ecl}: 自由ビット {q.free_bits} / 描きたいモジュール {len(target)}')

    results = []
    for m in range(8):
        grid, score, info = q.render(target, weight, m, a.budget, random.Random(a.seed + m))
        results.append((score, grid, info))
        print(f"  mask {m}: 一致率 {score:.3f}  不一致 {info['miss']}  上書き符号語 {info['forced']}")
    results.sort(key=lambda r: -r[0])
    for score, grid, info in results:
        if a.halftone and a.color and rgb_hi is not None:
            imgs = [(to_halftone_color(grid, q.L, rgb_hi, a.scale, max(c, a.center), dm, lm, a.margin), f'明るさ制限 {dm}/{lm}')
                    for dm, lm, c in COLOR_PRESETS]
        elif hi is not None:
            imgs = [(to_halftone(grid, q.L, hi, a.scale, a.center, a.margin), '')]
        else:
            imgs = [(to_image(grid, a.scale), '')]
        for img, note in imgs:
            dec = try_decode(img)
            if not (dec and all(t == a.data for _, t in dec)):
                continue
            if not a.no_robust and not robust_ok(img, a.scale):
                continue
            img.save(a.out)
            print(f"→ mask {info['mask']} を採用 (一致率 {score:.3f}) {note} "
                  f"読み取りOK: {[n for n, _ in dec]}  劣化テスト: {'省略' if a.no_robust else '全部OK'}  保存: {a.out}")
            return
        print(f"  mask {info['mask']} は条件を満たせず → 次の候補")
    sys.exit('どの候補もダメだった… --budget を下げるか version を上げてみて')


if __name__ == '__main__':
    main()

"""撮影っぽい劣化（縮小・ボケ・回転・JPEG・台形）をかけて読めるか試す"""
import sys, io, cv2, numpy as np, zxingcpp
from PIL import Image, ImageFilter
def variants(img):
    g = img.convert('L')
    W = g.width
    for px in (5, 3):        # 1モジュールあたりのピクセル数を落とす
        n = int(W * px / 12)
        yield f'{px}px', g.resize((n, n), Image.BILINEAR)
    yield 'blur', g.filter(ImageFilter.GaussianBlur(4))
    yield 'rot12', g.rotate(12, expand=True, fillcolor=255)
    b = io.BytesIO(); g.resize((W//3, W//3)).save(b, 'JPEG', quality=40); yield 'jpeg40', Image.open(b)
    a = np.array(g); h, w = a.shape
    M = cv2.getPerspectiveTransform(np.float32([[0,0],[w,0],[w,h],[0,h]]),
                                    np.float32([[w*.08,h*.05],[w*.95,0],[w,h],[0,h*.93]]))
    yield 'persp', Image.fromarray(cv2.warpPerspective(a, M, (w, h), borderValue=255))
    yield 'lowcontrast', g.point(lambda v: 70 + v * 0.45)
if __name__ == "__main__":
  for f in sys.argv[1:]:
    res = []
    for name, im in variants(Image.open(f)):
        ok = bool(zxingcpp.read_barcodes(im))
        res.append(name + ('○' if ok else '×'))
    print(f, ' '.join(res))

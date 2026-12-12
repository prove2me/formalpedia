-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm15_s1_book_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:45:52.299019+00:00
-- url     : https://prove2.me/submissions/73a03511-f9be-42d5-983e-fb413fa27379

import Mathlib
theorem solution (S x y z v1 w1 qbc t d : Int)
    (hsum : x + y + z = S)
    (hv : v1 + qbc ≤ y)
    (hw : w1 + qbc = z)
    (ht : t ≤ qbc)
    (hA : y + qbc ≤ d)
    (hC : x - v1 + w1 - 2 * t ≤ d) :
    S ≤ 3 * d := by omega

-- Prove2me | solution 2 for RectangularKroneckerSharp.sharp_pole_gap_case1_one_nonscalar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:00:15.584732+00:00
-- url     : https://prove2.me/submissions/429c17e9-8fea-4c26-be1d-ed10b74d5a34

import Mathlib.Tactic

theorem solution (m k A dimV : Int)
    (hm : m ≥ 4) (hk1 : k ≥ 1) (hkm : k ≤ m - 1)
    (hV : dimV ≤ (m - k) * (m * m))
    (hA : A ≥ (m - k) * (m - k) + k) :
    (m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + 2 * (m * m) - 3)) ≥
    m * m - 2 * m + 2 := by
  nlinarith [mul_nonneg (by omega : (0:Int) ≤ k - 1) (by omega : (0:Int) ≤ m - 1 - k), mul_nonneg (by omega : (0:Int) ≤ k - 1) (by omega : (0:Int) ≤ m - 4), mul_nonneg (by omega : (0:Int) ≤ m - 1 - k) (by omega : (0:Int) ≤ m - 4)]

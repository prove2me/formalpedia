-- Prove2me | solution 2 for RectangularKroneckerSharp.amgm3_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:57:50.754959+00:00
-- url     : https://prove2.me/submissions/2d1b7b71-e71f-4549-8fd8-6c8ec7fa5dda

import Mathlib.Tactic

theorem solution (a b c : Int) (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) :
    27 * (a * (b * c)) ≤ (a + b + c) * ((a + b + c) * (a + b + c)) := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)), mul_nonneg hc (sq_nonneg (a - b)), sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (add_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (b-c))) (sq_nonneg (a-c)))]

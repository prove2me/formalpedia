-- Prove2me | solution 2 for BrauerEPRMatching.pure_matching_regime_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:01:20.201069+00:00
-- url     : https://prove2.me/submissions/36284ced-b43e-4525-ab15-5679bea58fb1

import Mathlib.Tactic

theorem solution (d r_num r_den : Int)
    (hd : 2 ≤ d) (hr : r_den ≤ r_num * (d + 1)) :
    (d + 1) * (r_den + (d - 1) * r_num) ≤ 2 * (r_den + (d * d - 1) * r_num) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hr), sq_nonneg d, mul_self_nonneg (d-1)]

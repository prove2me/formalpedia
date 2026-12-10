-- Prove2me | solution 1 for BrauerEPRMatching.column_sum_matching_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:49:52.888388+00:00
-- url     : https://prove2.me/submissions/e2ebc90d-7c98-45cc-bdea-e29edc63fe74

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (d w_M w_F W nu : Int)
    (hd : 1 ≤ d) (hF : w_F ≤ W) (hM : w_M ≤ nu) :
    w_F + (d - 1) * w_M ≤ W + (d - 1) * nu := by
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hM)]

-- Prove2me | solution 1 for SchmidtHolonomyMatching.T26_alpha_theta_sos_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:34:56.688822+00:00
-- url     : https://prove2.me/submissions/7f53f88a-514d-4049-9e09-35a856923f9c

import Mathlib
theorem solution (m t : Int) (hm : 0 ≤ m) :
    0 ≤ m * ((1 - t) * (1 - t)) * ((m * t - 1) * (m * t - 1)) := by
  exact mul_nonneg (mul_nonneg hm (mul_self_nonneg _)) (mul_self_nonneg _)

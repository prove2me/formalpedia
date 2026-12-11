-- Prove2me | solution 1 for BkmEntropicCurvature.thm09_bkm_log_mean_anisotropy_taylor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:17:25.156733+00:00
-- url     : https://prove2.me/submissions/e5791ada-8f41-4afa-a3f0-2a6b673af586

import Mathlib.Tactic
theorem solution (r2 : Int) :
    3 * (1 + r2) - (3 + r2) * 1 = 2 * r2 /\
    (3 * (1 + r2) - (3 + r2) * (1 + 0) = 2 * r2) /\
    (2 * 6 = 12 /\ 4 * 3 = 12) := by
  refine ⟨by ring, by ring, by norm_num, by norm_num⟩

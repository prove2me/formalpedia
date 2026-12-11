-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm20_optical_bloch_amgm_optimal_dephasing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:38:05.816367+00:00
-- url     : https://prove2.me/submissions/b4bf29c3-ec39-4ac9-8485-b9144e19d327

import Mathlib

theorem solution (gd gu gp : Int) :
    (4 * gp * gp + gd * gu) * (4 * gp * gp + gd * gu) - 16 * gd * gu * gp * gp =
    (4 * gp * gp - gd * gu) * (4 * gp * gp - gd * gu) /\
    16 * gd * gu * gp * gp <= (4 * gp * gp + gd * gu) * (4 * gp * gp + gd * gu) := by
  refine ⟨by ring, ?_⟩
  nlinarith [mul_self_nonneg (4 * gp * gp - gd * gu)]

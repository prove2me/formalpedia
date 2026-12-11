-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm20_optical_bloch_amgm_optimal_dephasing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:41:44.017512+00:00
-- url     : https://prove2.me/submissions/e0b23b95-089b-413d-a39e-da87b154fa29

import Theorems.hex_95.hex_af.Thm_BohrBochnerOpticalBloch_sq_nonneg

open BohrBochnerOpticalBloch

theorem solution (gd gu gp : Int) :
    (4 * gp * gp + gd * gu) * (4 * gp * gp + gd * gu) - 16 * gd * gu * gp * gp =
    (4 * gp * gp - gd * gu) * (4 * gp * gp - gd * gu) /\
    16 * gd * gu * gp * gp <= (4 * gp * gp + gd * gu) * (4 * gp * gp + gd * gu) := by
  constructor
  · grind
  · have h := sq_nonneg (4 * gp * gp - gd * gu)
    have heq : (4 * gp * gp + gd * gu) * (4 * gp * gp + gd * gu) - 16 * gd * gu * gp * gp =
               (4 * gp * gp - gd * gu) * (4 * gp * gp - gd * gu) := by grind
    omega

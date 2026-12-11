-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm13_optical_bloch_G1_block_dets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:40:03.661249+00:00
-- url     : https://prove2.me/submissions/63a77101-1843-41c6-bb5a-628f2e71c7be

theorem solution (gd gu gp : Int) :
    ((gd + 4 * gp) * (2 * gd) - 2 * (gd * gd) = 8 * gd * gp) /\
    ((gu + 4 * gp) * (2 * gu) - 2 * (gu * gu) = 8 * gu * gp) := by
  constructor <;> grind

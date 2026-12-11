-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm21_optical_bloch_T0_undriven_discontinuity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:41:42.219021+00:00
-- url     : https://prove2.me/submissions/89b13905-4d33-4059-977f-b16365cd085d

import Mathlib
theorem solution (gd gp : Int)
    (hgd : 0 < gd) (hgp : 0 < gp) :
    (((gd + 4 * gp) * (gd + 4 * gp) - gd * (gd + 4 * gp)) = 4 * (gd * gp) + 16 * (gp * gp)) /\
    (0 < 4 * (gd * gp) + 16 * (gp * gp)) /\
    (4 * gp < gd -> 2 * (2 * gp) < gd) := by
  refine ⟨by ring, by positivity, fun h => by linarith⟩
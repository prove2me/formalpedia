-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm21_optical_bloch_T0_undriven_discontinuity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:42:00.633742+00:00
-- url     : https://prove2.me/submissions/60b002fd-ca25-4c6b-9e30-c740d54854d4

theorem solution (gd gp : Int)
    (hgd : 0 < gd) (hgp : 0 < gp) :
    (((gd + 4 * gp) * (gd + 4 * gp) - gd * (gd + 4 * gp)) = 4 * (gd * gp) + 16 * (gp * gp)) /\
    (0 < 4 * (gd * gp) + 16 * (gp * gp)) /\
    (4 * gp < gd -> 2 * (2 * gp) < gd) := by
  refine ⟨by grind, ?_, by omega⟩
  have h1 : 0 < gd * gp := Int.mul_pos hgd hgp
  have h2 : 0 < gp * gp := Int.mul_pos hgp hgp
  omega

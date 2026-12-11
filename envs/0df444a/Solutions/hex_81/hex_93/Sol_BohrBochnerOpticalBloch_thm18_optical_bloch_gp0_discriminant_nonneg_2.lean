-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm18_optical_bloch_gp0_discriminant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:41:16.162251+00:00
-- url     : https://prove2.me/submissions/7659d115-cfe9-4cce-84f7-cd8c6af01dc8

import Theorems.hex_95.hex_af.Thm_BohrBochnerOpticalBloch_sq_nonneg

open BohrBochnerOpticalBloch

theorem solution (gd gu Om : Int)
    (hgd : 0 < gd) (hgu : 0 < gu) :
    let b := -4 * (gd + gu) * (gd * gu - Om * Om)
    let a := 4 * gd * gu
    let c := gd * gu * (gd + gu) * (gd + gu) - 2 * Om * Om * (3 * gd * gd + 2 * gd * gu + gu * gu)
    b * b - 4 * a * c = 16 * (Om * Om * Om * Om * (gd + gu) * (gd + gu) +
                              4 * Om * Om * gd * gd * gd * gu) /\
    0 <= b * b - 4 * a * c := by
  constructor
  · grind
  · have h1 : 0 <= (Om * Om * (gd + gu)) * (Om * Om * (gd + gu)) := sq_nonneg (Om * Om * (gd + gu))
    have h2 : 0 <= (Om * gd) * (Om * gd) := sq_nonneg (Om * gd)
    have hgdgu : 0 <= gd * gu := Int.mul_nonneg (by omega) (by omega)
    have h4 : 0 <= gd * gu * ((Om * gd) * (Om * gd)) := Int.mul_nonneg hgdgu h2
    have heq : (-4 * (gd + gu) * (gd * gu - Om * Om)) * (-4 * (gd + gu) * (gd * gu - Om * Om)) -
               4 * (4 * gd * gu) * (gd * gu * (gd + gu) * (gd + gu) -
               2 * Om * Om * (3 * gd * gd + 2 * gd * gu + gu * gu)) =
               16 * ((Om * Om * (gd + gu)) * (Om * Om * (gd + gu)) +
                     4 * (gd * gu * ((Om * gd) * (Om * gd)))) := by grind
    rw [heq]
    omega

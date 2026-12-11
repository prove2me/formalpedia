-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm16_non_kms_harm_sign_reversal_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:59:04.273805+00:00
-- url     : https://prove2.me/submissions/55b973bc-13b2-417b-a5a7-2b389ce4f8d6

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (a d : Int) (hd : d > 0) (ha : a ≥ 8 * d) :
    a * a + d * d > 64 * d * d := by
  have h1 : a * a ≥ (8 * d) * (8 * d) := Int.mul_le_mul ha ha (by omega) (by omega)
  have h2 : d * d > 0 := Int.mul_pos hd hd
  have h3 : (8 * d) * (8 * d) = 64 * d * d := by grind
  omega

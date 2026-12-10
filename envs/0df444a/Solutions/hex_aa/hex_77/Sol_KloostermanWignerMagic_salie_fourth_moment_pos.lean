-- Prove2me | solution 1 for KloostermanWignerMagic.salie_fourth_moment_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:43:31.861079+00:00
-- url     : https://prove2.me/submissions/bdfb3a54-ab71-4284-84cb-d84bcaaadd79

import Theorems.hex_64.hex_e8.Thm_KloostermanWignerMagic_int_sq_nonneg

open KloostermanWignerMagic

theorem solution (p : Int) (hp : 3 ≤ p) :
    0 < 2 * p * p * p - 3 * p * p - 3 * p - 1 := by
  have hid : 2 * p * p * p - 3 * p * p - 3 * p - 1
      = (p - 3) * (2 * (p * p) + 3 * p + 6) + 17 := by grind
  rw [hid]
  have hsq : 0 ≤ p * p := int_sq_nonneg p
  have h1 : 0 ≤ (p - 3) * (2 * (p * p) + 3 * p + 6) := Int.mul_nonneg (by omega) (by omega)
  omega

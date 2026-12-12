-- Prove2me | solution 1 for QuaternionicChiralZeno.thm09_amgm_discriminant_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:54:26.014953+00:00
-- url     : https://prove2.me/submissions/01864914-0adb-436d-8342-6a779ce99678

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2
import Theorems.hex_b2.hex_2c.Thm_QuaternionicChiralZeno_sq_nonneg

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  have h1 : 2 * ((x + y + z) * (x + y + z) * (x + y + z) - 27 * x * y * z) =
      (x + y + 7 * z) * ((x - y) * (x - y))
    + (y + z + 7 * x) * ((y - z) * (y - z))
    + (z + x + 7 * y) * ((z - x) * (z - x)) := by grind
  have ht1 : 0 ≤ (x + y + 7 * z) * ((x - y) * (x - y)) :=
    Int.mul_nonneg (by omega) (sq_nonneg (x - y))
  have ht2 : 0 ≤ (y + z + 7 * x) * ((y - z) * (y - z)) :=
    Int.mul_nonneg (by omega) (sq_nonneg (y - z))
  have ht3 : 0 ≤ (z + x + 7 * y) * ((z - x) * (z - x)) :=
    Int.mul_nonneg (by omega) (sq_nonneg (z - x))
  omega

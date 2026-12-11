-- Prove2me | solution 1 for CommutatorEuler.disc_d5_orthogonal_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:17:24.417192+00:00
-- url     : https://prove2.me/submissions/1104f8e9-a946-4bc2-b965-7817c8e8f905

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (u v D E : Int)
    (hD : 0 ≤ D) (huM : u ≤ 25 * D) (hv0 : 0 ≤ v) (hvM : v ≤ 25 * E) :
    2750 * (D * E) ≤ 20250 * (D * E) - 28 * (u * v) := by
  have ha : u * v ≤ (25 * D) * v := Int.mul_le_mul_of_nonneg_right huM hv0
  have hb : (25 * D) * v ≤ (25 * D) * (25 * E) := Int.mul_le_mul_of_nonneg_left hvM (by omega)
  have h1 : u * v ≤ (25 * D) * (25 * E) := Int.le_trans ha hb
  have h2 : (25 * D) * (25 * E) = 625 * (D * E) := by ac_rfl
  omega

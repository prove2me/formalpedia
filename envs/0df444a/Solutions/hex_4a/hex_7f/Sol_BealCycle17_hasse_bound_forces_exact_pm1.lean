-- Prove2me | solution 1 for BealCycle17.hasse_bound_forces_exact_pm1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:20:11.422927+00:00
-- url     : https://prove2.me/submissions/a9ae234c-a73e-4128-9af5-696e9aa79f0f

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem solution :
    ∀ (p a : Int), p ≥ 7 → a * a ≤ 4 * p → (p ∣ (a - 1) ∨ p ∣ (a + 1)) → (a = 1 ∨ a = -1) := by
  intro p a hp hhasse hdiv
  have hsq : 4 * p < (p - 1) * (p - 1) := by
    have : (p - 1) * (p - 1) - 4 * p = (p - 7) * (p + 1) + 8 := by grind
    have hprod : (p - 7) * (p + 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    omega
  have hlt1 : a < p - 1 := by
    if hge : p - 1 ≤ a then
      have h2 : (p - 1) * (p - 1) ≤ a * a := Int.mul_le_mul hge hge (by omega) (by omega)
      omega
    else
      omega
  have hlt2 : -(p - 1) < a := by
    if hle : p - 1 ≤ -a then
      have h2 : (p - 1) * (p - 1) ≤ (-a) * (-a) := Int.mul_le_mul hle hle (by omega) (by omega)
      have h3 : (-a) * (-a) = a * a := by grind
      omega
    else
      omega
  rcases hdiv with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk0 : k = 0 := by
      if hpos : 1 ≤ k then
        have h1 : p * 1 ≤ p * k := Int.mul_le_mul_of_nonneg_left hpos (by omega)
        omega
      else if hneg : k ≤ -1 then
        have h1 : p * k ≤ p * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
        omega
      else
        omega
    left
    subst hk0
    omega
  · have hk0 : k = 0 := by
      if hpos : 1 ≤ k then
        have h1 : p * 1 ≤ p * k := Int.mul_le_mul_of_nonneg_left hpos (by omega)
        omega
      else if hneg : k ≤ -1 then
        have h1 : p * k ≤ p * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
        omega
      else
        omega
    right
    subst hk0
    omega

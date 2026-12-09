-- Prove2me | solution 1 for CyclePowerInertiaPhase.ceil_div_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:27:56.774267+00:00
-- url     : https://prove2.me/submissions/85448fb2-7653-4dd6-ad9d-c08fc975c4c4

import Definitions.hex_a3.hex_28.Def_CyclePowerInertiaPhaseCore_8VF9AH

open CyclePowerInertiaPhase

theorem solution (k a : Nat) (hk : k ≥ 2) :
    (a + k - 1) / k = if a % k = 0 then a / k else a / k + 1 := by
  have hkpos : 0 < k := by omega
  have hdiv : k * (a / k) + a % k = a := Nat.div_add_mod a k
  have hlt : a % k < k := Nat.mod_lt a hkpos
  match hr : a % k with
  | 0 =>
    simp only [↓reduceIte]
    have h1 : a + k - 1 = (k - 1) + k * (a / k) := by omega
    rw [h1, Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt (by omega : k - 1 < k), Nat.zero_add]
  | r' + 1 =>
    have hne : ¬ (r' + 1 = 0) := by omega
    simp only [hne, ↓reduceIte]
    have h1 : a + k - 1 = r' + k * (a / k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h1, Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt (by omega : r' < k), Nat.zero_add]

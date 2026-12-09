-- Prove2me | solution 1 for IntegralResistanceCore.twelve_dvd_mult4_cube_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:13:44.956318+00:00
-- url     : https://prove2.me/submissions/bd5d2f0b-db4a-4a86-a902-6ce4ce12cf79

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (k : Nat) (hk : 1 ≤ k) :
    12 ∣ (4 * k) * ((4 * k) * (4 * k) - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : 4 * (j + 1) * (4 * (j + 1) * (4 * (j + 1)) - 1) = 4 * ((j + 1) * (16 * j * j + 32 * j + 15)) := by
    have : 4 * (j + 1) * (4 * (j + 1)) - 1 = 16 * j * j + 32 * j + 15 := by
      apply Nat.sub_eq_of_eq_add; grind
    rw [this]; grind
  rw [e]
  show 4 * 3 ∣ _
  apply Nat.mul_dvd_mul_left 4
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h <;>
    simp [Nat.mul_mod, Nat.add_mod, h]

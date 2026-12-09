-- Prove2me | solution 1 for IntegralResistanceCore.six_dvd_even_cube_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:13:42.714402+00:00
-- url     : https://prove2.me/submissions/6384a048-0218-4260-bf0a-c08d411e79dc

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (k : Nat) (hk : 1 ≤ k) :
    6 ∣ (2 * k) * ((2 * k) * (2 * k) - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : 2 * (j + 1) * (2 * (j + 1) * (2 * (j + 1)) - 1) = 2 * ((j + 1) * (4 * j * j + 8 * j + 3)) := by
    have : 2 * (j + 1) * (2 * (j + 1)) - 1 = 4 * j * j + 8 * j + 3 := by
      apply Nat.sub_eq_of_eq_add; grind
    rw [this]; grind
  rw [e]
  show 2 * 3 ∣ _
  apply Nat.mul_dvd_mul_left 2
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h <;>
    simp [Nat.mul_mod, Nat.add_mod, h]

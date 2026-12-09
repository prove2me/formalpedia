-- Prove2me | solution 2 for IntegralResistanceCore.twelve_dvd_odd_cube_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:13:47.225882+00:00
-- url     : https://prove2.me/submissions/46ebed8a-cae9-4f64-82d6-10bdd2124f0e

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (k : Nat) :
    12 ∣ (2 * k + 1) * ((2 * k + 1) * (2 * k + 1) - 1) := by
  have e : (2 * k + 1) * ((2 * k + 1) * (2 * k + 1) - 1) = 4 * ((2 * k + 1) * (k * (k + 1))) := by
    have : (2 * k + 1) * (2 * k + 1) - 1 = 4 * (k * (k + 1)) := by
      apply Nat.sub_eq_of_eq_add; grind
    rw [this]; grind
  rw [e]
  show 4 * 3 ∣ _
  apply Nat.mul_dvd_mul_left 4
  apply Nat.dvd_of_mod_eq_zero
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;>
    simp [Nat.mul_mod, Nat.add_mod, h]

-- Prove2me | solution 1 for SignlessLaplacianCore.four_dvd_of_odd_left
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:16:52.325338+00:00
-- url     : https://prove2.me/submissions/c73c4bdd-a6bc-43cc-8f75-091678b9fdec

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (a b : Nat) (hodd : a % 2 = 1) (h4 : 4 ∣ a * b) :
    4 ∣ b := by
  apply Nat.dvd_of_mod_eq_zero
  have h := Nat.mod_eq_zero_of_dvd h4
  rw [Nat.mul_mod] at h
  have ha : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb | hb | hb <;> simp [ha, hb] at h ⊢

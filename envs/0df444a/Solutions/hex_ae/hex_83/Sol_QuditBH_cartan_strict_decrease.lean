-- Prove2me | solution 1 for QuditBH.cartan_strict_decrease
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T14:58:21.866498+00:00
-- url     : https://prove2.me/submissions/69ff35a2-bc4e-4756-bb69-f8505cce08b6

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (j : Nat) (hj : 2 <= j) :
    (j - 1) * (j - 1) * j < (j - 1) * j * (j + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := by omega
  rw [e1, Nat.mul_right_comm (k + 1) (k + 1) (k + 2), Nat.mul_assoc, Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (by omega)
  apply Nat.mul_lt_mul_of_pos_left _ (by omega)
  omega

-- Prove2me | solution 2 for QuditBH.cartan_strict_decrease
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:02:34.855766+00:00
-- url     : https://prove2.me/submissions/c796cf6e-fb3b-4e53-80be-1603b96d65f7

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (j : Nat) (hj : 2 <= j) :
    (j - 1) * (j - 1) * j < (j - 1) * j * (j + 1) := by
  have h1 : 0 < j - 1 := by omega
  have h2 : j - 1 < j + 1 := by omega
  have h3 : (j - 1) * (j - 1) < (j - 1) * (j + 1) := Nat.mul_lt_mul_of_pos_left h2 h1
  have h4 : 0 < j := by omega
  have h5 : (j - 1) * (j - 1) * j < (j - 1) * (j + 1) * j := Nat.mul_lt_mul_of_pos_right h3 h4
  have h6 : (j - 1) * (j + 1) * j = (j - 1) * j * (j + 1) := by
    rw [Nat.mul_assoc, Nat.mul_comm (j + 1) j, ← Nat.mul_assoc]
  omega

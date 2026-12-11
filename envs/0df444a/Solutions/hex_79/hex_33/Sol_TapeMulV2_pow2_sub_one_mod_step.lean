-- Prove2me | solution 1 for TapeMulV2.pow2_sub_one_mod_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:02:44.114589+00:00
-- url     : https://prove2.me/submissions/3f7eba50-1269-4162-b5e8-079d57fa408e

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (a b : Nat) (h : b ≤ a) :
    (2 ^ a - 1) = (2 ^ (a - b)) * (2 ^ b - 1) + (2 ^ (a - b) - 1) := by
  have hpow : 2 ^ a = 2 ^ (a - b) * 2 ^ b := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h]
  have h1 : 1 ≤ 2 ^ (a - b) := Nat.pow_pos (by decide)
  have h2 : 1 ≤ 2 ^ b := Nat.pow_pos (by decide)
  have hmul : 2 ^ (a - b) * (2 ^ b - 1) + 2 ^ (a - b) = 2 ^ (a - b) * 2 ^ b := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h2]
  omega

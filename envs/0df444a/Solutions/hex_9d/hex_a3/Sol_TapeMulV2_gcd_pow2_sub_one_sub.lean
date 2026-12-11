-- Prove2me | solution 1 for TapeMulV2.gcd_pow2_sub_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:03:00.758827+00:00
-- url     : https://prove2.me/submissions/53336dec-40f5-47d3-b340-db85c78f6ee1

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_79.hex_33.Thm_TapeMulV2_pow2_sub_one_mod_step

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (a b : Nat) (h : b ≤ a) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = Nat.gcd (2 ^ (a - b) - 1) (2 ^ b - 1) := by
  have heq := pow2_sub_one_mod_step a b h
  rw [heq]
  have hcomm : 2 ^ (a - b) * (2 ^ b - 1) + (2 ^ (a - b) - 1) =
      (2 ^ (a - b) - 1) + 2 ^ (a - b) * (2 ^ b - 1) := Nat.add_comm _ _
  rw [hcomm, Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]

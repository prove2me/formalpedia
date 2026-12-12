-- Prove2me | solution 1 for FoldedCubeStarConesSNF.pow2_cart_dominates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:18:55.570918+00:00
-- url     : https://prove2.me/submissions/03385aa0-0a5f-4da9-ac64-6be26eee382a

import Theorems.hex_ba.hex_e4.Thm_FoldedCubeStarConesSNF_pow2_mul_d_gt_twice_sq

open FoldedCubeStarConesSNF

theorem solution (d m : Nat) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    (d + 1) * (d + 1) < 2 ^ d * ((d - 1) * m + d + 1) := by
  have h1 : 2 * ((d + 1) * (d + 1)) < 2 ^ (d + 1) * d := pow2_mul_d_gt_twice_sq d hd
  have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdm : 2 * d ≤ (d - 1) * m + d + 1 := by
    have h2 : (d - 1) * 2 ≤ (d - 1) * m := Nat.mul_le_mul_left (d - 1) hm
    have h2c : 2 * (d - 1) = (d - 1) * 2 := Nat.mul_comm 2 (d - 1)
    omega
  have hmul : 2 ^ d * (2 * d) ≤ 2 ^ d * ((d - 1) * m + d + 1) := Nat.mul_le_mul_left (2 ^ d) hdm
  have ha : 2 * (2 ^ d * d) = 2 ^ d * (2 * d) := by
    rw [Nat.mul_comm 2 (2 ^ d * d), Nat.mul_assoc, Nat.mul_comm d 2]
  rw [hp, Nat.mul_assoc 2 (2 ^ d) d, ha] at h1
  omega

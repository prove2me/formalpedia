-- Prove2me | solution 1 for FoldedCubeStarConesSNF.strong_dge4_base
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:17:04.555752+00:00
-- url     : https://prove2.me/submissions/7293ab6f-7f10-4a83-98fb-5d20906ee20a

import Theorems.hex_66.hex_78.Thm_FoldedCubeStarConesSNF_pow2_gt_twice_add_6

open FoldedCubeStarConesSNF

theorem solution (d : Nat) (hd : 4 ≤ d) :
    2 * (2 * ((d + 2) * (d + 2)) - (d + 3) * (d + 3)) < 2 ^ d * (d - 1) := by
  induction d with
  | zero => omega
  | succ k ih =>
    if hk : 4 ≤ k then
      have h1 : 2 * (2 * ((k + 2) * (k + 2)) - (k + 3) * (k + 3)) < 2 ^ k * (k - 1) := ih hk
      have hgt : 2 * k + 6 < 2 ^ k := pow2_gt_twice_add_6 k hk
      have h2gt : 2 * (2 * k + 6) < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left hgt (by omega)
      have h4k6 : 4 * k + 6 ≤ 2 * 2 ^ k := by
        rw [Nat.mul_add 2 (2 * k) 6, ← Nat.mul_assoc 2 2 k] at h2gt
        omega
      have hsub : 2 * (2 * ((k + 1 + 2) * (k + 1 + 2)) - (k + 1 + 3) * (k + 1 + 3)) =
          2 * (2 * ((k + 2) * (k + 2)) - (k + 3) * (k + 3)) + 4 * k + 6 := by
        have hc1 : k + 1 + 2 = k + 3 := by omega
        have hc2 : k + 1 + 3 = k + 4 := by omega
        have a1 : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by rw [Nat.add_mul k 2, Nat.mul_add k k 2]; omega
        have a2 : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by rw [Nat.add_mul k 3, Nat.mul_add k k 3]; omega
        have a3 : (k + 4) * (k + 4) = k * k + 8 * k + 16 := by rw [Nat.add_mul k 4, Nat.mul_add k k 4]; omega
        rw [hc1, hc2]
        omega
      have hrhs : 2 ^ (k + 1) * (k + 1 - 1) = 2 * (2 ^ k * (k - 1)) + 2 * 2 ^ k := by
        have hksub : k + 1 - 1 = (k - 1) + 1 := by omega
        calc 2 ^ (k + 1) * (k + 1 - 1)
            = (2 ^ k * 2) * ((k - 1) + 1) := by rw [Nat.pow_succ 2 k, hksub]
          _ = 2 ^ k * 2 * (k - 1) + 2 ^ k * 2 := by rw [Nat.mul_add (2 ^ k * 2) (k - 1) 1, Nat.mul_one]
          _ = 2 * (2 ^ k * (k - 1)) + 2 * 2 ^ k := by
              rw [Nat.mul_assoc (2 ^ k) 2 (k - 1), Nat.mul_left_comm (2 ^ k) 2 (k - 1), Nat.mul_comm (2 ^ k) 2]
      omega
    else
      have hk3 : k = 3 := by omega
      subst hk3
      decide

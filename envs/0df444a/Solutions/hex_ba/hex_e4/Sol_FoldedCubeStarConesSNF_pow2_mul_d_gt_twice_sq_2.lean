-- Prove2me | solution 2 for FoldedCubeStarConesSNF.pow2_mul_d_gt_twice_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:16:14.908372+00:00
-- url     : https://prove2.me/submissions/ae4329cd-5570-4ae7-af70-dd08e34dd1a3

import Theorems.hex_0c.hex_4e.Thm_FoldedCubeStarConesSNF_pow2_gt_d_plus_2

open FoldedCubeStarConesSNF

theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 * ((d + 1) * (d + 1)) < 2 ^ (d + 1) * d := by
  induction d with
  | zero => omega
  | succ k ih =>
    if hk : 3 ≤ k then
      have h1 : 2 * ((k + 1) * (k + 1)) < 2 ^ (k + 1) * k := ih hk
      have hgt : k + 2 < 2 ^ k := pow2_gt_d_plus_2 k hk
      have h4gt : 4 * (k + 2) < 4 * 2 ^ k := Nat.mul_lt_mul_of_pos_left hgt (by omega)
      have h4gt2 : 4 * k + 8 ≤ 4 * 2 ^ k := by rw [Nat.mul_add 4 k 2] at h4gt; omega
      have hexp : 2 * ((k + 1 + 1) * (k + 1 + 1)) = 2 * ((k + 1) * (k + 1)) + 4 * k + 6 := by
        have ha : (k + 1 + 1) * (k + 1 + 1) = (k + 1) * (k + 1) + 2 * k + 3 := by
          rw [Nat.add_mul (k + 1) 1, Nat.mul_add (k + 1) (k + 1) 1]
          omega
        omega
      have hrhs : 2 ^ (k + 1 + 1) * (k + 1) = 2 * (2 ^ (k + 1) * k) + 4 * 2 ^ k := by
        calc 2 ^ (k + 1 + 1) * (k + 1)
            = (2 ^ (k + 1) * 2) * (k + 1) := by rw [Nat.pow_succ 2 (k + 1)]
          _ = 2 ^ (k + 1) * 2 * k + 2 ^ (k + 1) * 2 := by rw [Nat.mul_add (2 ^ (k + 1) * 2) k 1, Nat.mul_one]
          _ = 2 * (2 ^ (k + 1) * k) + 4 * 2 ^ k := by
              have ha : 2 ^ (k + 1) * 2 * k = 2 * (2 ^ (k + 1) * k) := by
                rw [Nat.mul_assoc (2 ^ (k + 1)) 2 k, Nat.mul_left_comm (2 ^ (k + 1)) 2 k]
              have hb : 2 ^ (k + 1) * 2 = 4 * 2 ^ k := by
                rw [Nat.pow_succ 2 k, Nat.mul_assoc, Nat.mul_comm (2 ^ k) 4]
              rw [ha, hb]
      omega
    else
      have hk2 : k = 2 := by omega
      subst hk2
      decide

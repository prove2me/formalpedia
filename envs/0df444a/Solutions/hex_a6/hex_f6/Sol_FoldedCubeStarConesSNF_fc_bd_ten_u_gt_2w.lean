-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_bd_ten_u_gt_2w
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:21:14.625206+00:00
-- url     : https://prove2.me/submissions/eb20fdf2-1442-4cb1-82c9-25cbd94033b5

import Theorems.hex_8c.hex_55.Thm_FoldedCubeStarConesSNF_mul_le_mul_both
import Theorems.hex_c1.hex_32.Thm_FoldedCubeStarConesSNF_ten_margin_d_ge_3

open FoldedCubeStarConesSNF

theorem solution (d m : Nat) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    2 * ((d + 1) * (d + 1) * m - 4) < 2 ^ (d + 1) * (d * m - 1) := by
  have hmargin : 2 * ((d + 1) * (d + 1)) + 2 ^ d ≤ 2 ^ (d + 1) * d := ten_margin_d_ge_3 d hd
  have hmul : (2 * ((d + 1) * (d + 1)) + 2 ^ d) * m ≤ (2 ^ (d + 1) * d) * m :=
    Nat.mul_le_mul_right m hmargin
  rw [Nat.add_mul] at hmul
  have hm2pow : 2 ^ (d + 1) ≤ 2 ^ d * m := by
    have h1 : 2 ^ d * 2 ≤ 2 ^ d * m := Nat.mul_le_mul_left (2 ^ d) hm
    rw [Nat.pow_succ]
    exact h1
  have hdm : 1 ≤ d * m := Nat.mul_pos (by omega) (by omega)
  have hdm_sub : 2 ^ (d + 1) * (d * m - 1) + 2 ^ (d + 1) = 2 ^ (d + 1) * d * m := by
    have hle : 2 ^ (d + 1) ≤ 2 ^ (d + 1) * (d * m) := Nat.le_mul_of_pos_right (2 ^ (d + 1)) hdm
    calc 2 ^ (d + 1) * (d * m - 1) + 2 ^ (d + 1)
        = (2 ^ (d + 1) * (d * m) - 2 ^ (d + 1)) + 2 ^ (d + 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      _ = 2 ^ (d + 1) * (d * m) := Nat.sub_add_cancel hle
      _ = 2 ^ (d + 1) * d * m := (Nat.mul_assoc (2 ^ (d + 1)) d m).symm
  have hw_le : 4 ≤ (d + 1) * (d + 1) * m := by
    have : 16 * 2 ≤ (d + 1) * (d + 1) * m := mul_le_mul_both (mul_le_mul_both (by omega : 4 ≤ d + 1) (by omega : 4 ≤ d + 1)) hm
    omega
  have hw_sub : 2 * ((d + 1) * (d + 1) * m - 4) + 8 = 2 * ((d + 1) * (d + 1) * m) := by
    rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (by omega : 2 * 4 ≤ 2 * ((d + 1) * (d + 1) * m))]
  have ha1 : 2 * ((d + 1) * (d + 1) * m) = 2 * ((d + 1) * (d + 1)) * m := by
    rw [Nat.mul_assoc 2 ((d + 1) * (d + 1)) m]
  omega

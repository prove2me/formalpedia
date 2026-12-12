-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_ba_nonsingular_strong
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:19:56.664647+00:00
-- url     : https://prove2.me/submissions/7f365202-731f-4ead-b232-baed83f62553

import Theorems.hex_8c.hex_55.Thm_FoldedCubeStarConesSNF_mul_le_mul_both
import Theorems.hex_d1.hex_c4.Thm_FoldedCubeStarConesSNF_strong_core_d_ge_3

open FoldedCubeStarConesSNF

theorem solution (a eps d m : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (hm : 2 ≤ m) (he : eps ≤ 1) :
    eps * (a - 1) * ((d + 2) * (d + 2) * m) <
      2 ^ d * a * ((d + 3) * m - (d + 1)) + eps * (a - 1) * ((d + 1) * (d + 1)) := by
  have h2bound : (d + 5) * m ≤ 2 * ((d + 3) * m - (d + 1)) := by
    have hle : d + 1 ≤ (d + 3) * m := by
      have : (d + 1) * 2 ≤ (d + 3) * m := mul_le_mul_both (by omega) hm
      omega
    have heq1 : 2 * ((d + 3) * m - (d + 1)) = 2 * ((d + 3) * m) - 2 * (d + 1) :=
      Nat.mul_sub_left_distrib 2 ((d + 3) * m) (d + 1)
    have hle2 : 2 * (d + 1) ≤ 2 * ((d + 3) * m) := by omega
    have heq2 : (d + 5) * m + (d + 1) * m = 2 * ((d + 3) * m) := by
      rw [← Nat.add_mul (d + 5) (d + 1) m, ← Nat.mul_assoc 2 (d + 3) m]
      congr 1
      omega
    have h2m : (d + 1) * 2 ≤ (d + 1) * m := Nat.mul_le_mul_left (d + 1) hm
    have h2mc : 2 * (d + 1) = (d + 1) * 2 := Nat.mul_comm 2 (d + 1)
    omega
  have hcore : 2 * ((d + 2) * (d + 2)) < 2 ^ d * (d + 5) := strong_core_d_ge_3 d hd
  have hmain : 2 * ((d + 2) * (d + 2) * m) < 2 ^ d * (2 * ((d + 3) * m - (d + 1))) := by
    have ha1 : 2 * ((d + 2) * (d + 2) * m) = (2 * ((d + 2) * (d + 2))) * m := by
      rw [← Nat.mul_assoc 2 ((d + 2) * (d + 2)) m]
    have ha2 : (2 * ((d + 2) * (d + 2))) * m < (2 ^ d * (d + 5)) * m :=
      Nat.mul_lt_mul_of_pos_right hcore (by omega)
    have ha3 : (2 ^ d * (d + 5)) * m = 2 ^ d * ((d + 5) * m) := Nat.mul_assoc (2 ^ d) (d + 5) m
    have ha4 : 2 ^ d * ((d + 5) * m) ≤ 2 ^ d * (2 * ((d + 3) * m - (d + 1))) :=
      Nat.mul_le_mul_left (2 ^ d) h2bound
    omega
  have hcancel : (d + 2) * (d + 2) * m < 2 ^ d * ((d + 3) * m - (d + 1)) := by
    have ha5 : 2 ^ d * (2 * ((d + 3) * m - (d + 1))) = 2 * (2 ^ d * ((d + 3) * m - (d + 1))) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
    omega
  have ha_le : eps * (a - 1) ≤ a := by
    rcases Nat.eq_zero_or_pos eps with rfl | hpos
    · simp
    · have : eps = 1 := by omega
      subst this
      omega
  have hb1 : eps * (a - 1) * ((d + 2) * (d + 2) * m) ≤ a * ((d + 2) * (d + 2) * m) :=
    Nat.mul_le_mul_right _ ha_le
  have hb2 : a * ((d + 2) * (d + 2) * m) < a * (2 ^ d * ((d + 3) * m - (d + 1))) :=
    Nat.mul_lt_mul_of_pos_left hcancel (by omega)
  have hb3 : a * (2 ^ d * ((d + 3) * m - (d + 1))) = 2 ^ d * a * ((d + 3) * m - (d + 1)) := by
    rw [← Nat.mul_assoc a (2 ^ d), Nat.mul_comm a (2 ^ d)]
  omega

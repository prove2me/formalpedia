-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_bd_cart_eps1_age3_no_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:20:41.342313+00:00
-- url     : https://prove2.me/submissions/ba44b5a9-0d04-4d1d-8306-9ee50555e041

import Theorems.hex_66.hex_78.Thm_FoldedCubeStarConesSNF_pow2_gt_twice_add_6

open FoldedCubeStarConesSNF

theorem solution (a d m : Nat) (ha : 3 ≤ a) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    let u0 := 2 ^ d * ((d + 1) * (m + 1) + 2)
    (a - 1) * ((d + 3) * (d + 3)) < (a - 2) * u0 + (a - 1) * m := by
  intro u0
  have hu : 2 * ((d + 3) * (d + 3)) < u0 := by
    dsimp [u0]
    rcases (by omega : d = 3 ∨ 4 ≤ d) with rfl | hd4
    · have : (3 + 1) * 3 + 2 ≤ (3 + 1) * (m + 1) + 2 := by
        have hm3 := Nat.mul_le_mul_left 4 (by omega : 3 ≤ m + 1)
        omega
      have : 8 * 14 ≤ 2 ^ 3 * ((3 + 1) * (m + 1) + 2) := Nat.mul_le_mul_left 8 this
      omega
    · have hgt2 : 2 * (d + 3) < 2 ^ d := by
        have := pow2_gt_twice_add_6 d hd4
        omega
      have h1 : 2 * (d + 3) ≤ (d + 1) * (m + 1) + 2 := by
        have : (d + 1) * 3 ≤ (d + 1) * (m + 1) := Nat.mul_le_mul_left (d + 1) (by omega)
        omega
      have h2 : d + 3 < 2 ^ d := by omega
      have h3 : (d + 3) * (2 * (d + 3)) < 2 ^ d * ((d + 1) * (m + 1) + 2) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (by omega)) (Nat.mul_le_mul_left (2 ^ d) h1)
      have ha0 : (d + 3) * (2 * (d + 3)) = 2 * ((d + 3) * (d + 3)) := by
        rw [Nat.mul_comm 2 (d + 3), ← Nat.mul_assoc, Nat.mul_comm ((d + 3) * (d + 3)) 2]
      omega
  have hcoef : (a - 1) ≤ 2 * (a - 2) := by omega
  have hw : (a - 1) * ((d + 3) * (d + 3)) ≤ (a - 2) * (2 * ((d + 3) * (d + 3))) := by
    have : 2 * (a - 2) * ((d + 3) * (d + 3)) = (a - 2) * (2 * ((d + 3) * (d + 3))) := by
      rw [Nat.mul_comm 2 (a - 2), Nat.mul_assoc]
    have hsub : (a - 1) * ((d + 3) * (d + 3)) ≤ (2 * (a - 2)) * ((d + 3) * (d + 3)) :=
      Nat.mul_le_mul_right _ hcoef
    omega
  have hw2 : (a - 2) * (2 * ((d + 3) * (d + 3))) < (a - 2) * u0 :=
    Nat.mul_lt_mul_of_pos_left hu (by omega)
  omega

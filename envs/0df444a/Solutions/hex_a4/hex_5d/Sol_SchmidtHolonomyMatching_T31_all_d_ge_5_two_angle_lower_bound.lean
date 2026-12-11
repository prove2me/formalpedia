-- Prove2me | solution 1 for SchmidtHolonomyMatching.T31_all_d_ge_5_two_angle_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:39:41.318708+00:00
-- url     : https://prove2.me/submissions/50cdac47-c42f-48ed-b195-d4aa0d8c0ab7

import Theorems.hex_c3.hex_1b.Thm_SchmidtHolonomyMatching_T29_dc5_cubic_positive_all_d_ge_5
import Theorems.hex_ad.hex_99.Thm_SchmidtHolonomyMatching_mul_nonneg_three

open SchmidtHolonomyMatching

theorem solution (d a b : Int)
    (hd : 5 ≤ d) (_ha : 0 ≤ a) (_hb : 0 < b) :
    (b ≤ d * a →
      (d * d + d - 1) * (b + (d - 1) * a) ≤ (2 * d - 1) * (b + (d * d - 1) * a)) ∧
    (d * a ≤ b →
      (d * d + d - 1) * (d - 1) * (b + (d - 1) * a)
      ≤ (2 * d - 1) * ((d * d - 3 * d + 3) * b + (3 * d * d - 5 * d + 1) * a)) := by
  constructor
  · intro hge
    have hnn : 0 ≤ d * (d - 1) * (d * a - b) :=
      mul_nonneg_three d (d - 1) (d * a - b) (by omega) (by omega) (by omega)
    have hid :
        (2 * d - 1) * (b + (d * d - 1) * a) - (d * d + d - 1) * (b + (d - 1) * a)
        = d * (d - 1) * (d * a - b) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul, Int.mul_assoc]
      omega
    omega
  · intro hle
    have hP : 0 < d * d * d - 7 * (d * d) + 11 * d - 4 := T29_dc5_cubic_positive_all_d_ge_5 d hd
    have hnn : 0 ≤ (d * d * d - 7 * (d * d) + 11 * d - 4) * (b - d * a) :=
      Int.mul_nonneg (by omega) (by omega)
    have hid :
        (2 * d - 1) * ((d * d - 3 * d + 3) * b + (3 * d * d - 5 * d + 1) * a)
        - (d * d + d - 1) * (d - 1) * (b + (d - 1) * a)
        = (d * d * d - 7 * (d * d) + 11 * d - 4) * (b - d * a) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul, Int.mul_assoc]
      have r3 : ∀ x : Int, d * (3 * x) = 3 * (d * x) := fun x => Int.mul_left_comm d 3 x
      have r5 : ∀ x : Int, d * (5 * x) = 5 * (d * x) := fun x => Int.mul_left_comm d 5 x
      simp only [r3, r5]
      omega
    omega

-- Prove2me | solution 2 for NeighbourlySimplicesUniqueness.simplex_and_based_bounds_d4_to_d7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.249502+00:00
-- url     : https://prove2.me/submissions/5a837e85-8948-4c31-b96c-e7856a180278

import Mathlib
theorem solution
    (S4 S5 S6 b4 b5 b6 b7 : Nat)
    (hS4 : S4 < 24) (hS5 : S5 < 48) (hS6 : S6 < 96)
    (hb4 : b4 < 12) (hb5 : b5 < 24) (hb6 : b6 < 48) (hb7 : b7 < 96) :
    S4 ≤ 23 ∧ S5 ≤ 47 ∧ S6 ≤ 95 ∧ b4 ≤ 11 ∧ b5 ≤ 23 ∧ b6 ≤ 47 ∧ b7 ≤ 95 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop

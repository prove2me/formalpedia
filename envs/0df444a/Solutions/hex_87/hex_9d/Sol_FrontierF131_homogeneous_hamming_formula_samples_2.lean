-- Prove2me | solution 2 for FrontierF131.homogeneous_hamming_formula_samples
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:44.838517+00:00
-- url     : https://prove2.me/submissions/e1c958b3-39e4-4ad7-9e68-8d62b7964302

import Mathlib
theorem solution :
    let d3q5 := 3 * 4 * 5 * 5
    let snf35 := 1 * 1 * 5 * (3 * 5 * 4)
    let d4q3 := 4 * 2 * 3 * 3 * 3
    let snf43 := 1 * 1 * 3 * 3 * (4 * 3 * 2)
    d3q5 = 300 ∧ snf35 = 300 ∧ d4q3 = 216 ∧ snf43 = 216 := by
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

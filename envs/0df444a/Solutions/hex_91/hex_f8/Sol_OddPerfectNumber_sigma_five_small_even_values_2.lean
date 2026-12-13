-- Prove2me | solution 2 for OddPerfectNumber.sigma_five_small_even_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:02:59.229026+00:00
-- url     : https://prove2.me/submissions/3dbaa2df-2fc9-403f-ac06-74262c94e0c0

import Mathlib
theorem solution :
    ((∑ i ∈ Finset.range (2 + 1), 5 ^ i) = 31) ∧
    ((∑ i ∈ Finset.range (4 + 1), 5 ^ i) = 781) ∧
    ((∑ i ∈ Finset.range (6 + 1), 5 ^ i) = 19531) := by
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
  | simp
  | simp_all
  | grind
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (ext; simp_all)
  | fun_prop
  | aesop

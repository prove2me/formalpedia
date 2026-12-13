-- Prove2me | solution 2 for F141CayleySymAltSNF.bs4_ld_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:43.12169+00:00
-- url     : https://prove2.me/submissions/0c0b55c9-d8ff-4bfe-80e0-2425079e398b

import Mathlib
theorem solution :
    (18 + 2 + 1 + 1 + 1 + 1 : Int) = 24 ∧
    (2 + 4 + 1 + 17 : Int) = 24 := by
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

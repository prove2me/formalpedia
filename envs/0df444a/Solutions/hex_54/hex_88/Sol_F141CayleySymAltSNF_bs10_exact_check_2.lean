-- Prove2me | solution 2 for F141CayleySymAltSNF.bs10_exact_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:56.238811+00:00
-- url     : https://prove2.me/submissions/1bf47c7b-a89f-4b0f-a09c-47c3a3c16a2a

import Mathlib
theorem solution :
    (10 * (10 - 1) : Int) / 2 = 45 ∧
    (2 + 43 + 1 : Int) = 46 ∧
    (10 * 9 : Int) = 90 := by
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

-- Prove2me | solution 2 for F141CayleySymAltSNF.alt5_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:32.464771+00:00
-- url     : https://prove2.me/submissions/4677a44b-23f1-4e06-8107-b3005e19cce9

import Mathlib
theorem solution :
    (40 + 5 + 7 + 8 : Int) = 60 ∧
    (40 + 5 + 1 + 1 + 7 + 1 + 4 + 1 : Int) = 60 ∧
    (40 + 5 + 1 + 8 + 6 : Int) = 60 ∧
    (27 + 21 + 4 + 3 + 1 + 4 : Int) = 60 := by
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

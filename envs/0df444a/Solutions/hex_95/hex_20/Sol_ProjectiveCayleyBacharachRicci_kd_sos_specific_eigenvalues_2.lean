-- Prove2me | solution 2 for ProjectiveCayleyBacharachRicci.kd_sos_specific_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:38.606703+00:00
-- url     : https://prove2.me/submissions/de28a952-cbd2-4ca4-ba81-66bb23e63739

import Mathlib
import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci
theorem solution :
    (3^3 - 3^2 + 4*3 - 1 : Int) = 29 ∧ 3 * 5^2 = 75 ∧
    (4^3 - 4^2 + 4*4 - 1 : Int) * 16 = 7 * (4 * 6^2) ∧
    (5^3 - 5^2 + 4*5 - 1 : Int) * 35 = 17 * (5 * 7^2) ∧
    (6^3 - 6^2 + 4*6 - 1 : Int) = 203 ∧ 6 * 8^2 = 384 := by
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

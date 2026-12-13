-- Prove2me | solution 2 for YM211.d4_l2_jacobi_shell_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:59.348998+00:00
-- url     : https://prove2.me/submissions/d47ddedd-89b8-421b-9eba-327291e59842

import Mathlib
import Definitions.hex_13.hex_3d.Def_Core_95B96Y

open YM211
theorem solution :
    24 * 1 = 24 ∧
    24 * 1 = 24 ∧
    24 * (1 + 3) = 96 ∧
    24 * 1 = 24 ∧
    24 * (1 + 5) = 144 ∧
    24 * (1 + 3) = 96 ∧
    24 * (1 + 7) = 192 ∧
    24 * 1 = 24 := by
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

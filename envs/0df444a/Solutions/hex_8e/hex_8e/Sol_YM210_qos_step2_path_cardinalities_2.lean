-- Prove2me | solution 2 for YM210.qos_step2_path_cardinalities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:43.00598+00:00
-- url     : https://prove2.me/submissions/088e7d8c-cc46-4fdb-a82b-3c09c87e5a99

import Mathlib
import Definitions.hex_b1.hex_07.Def_Core_88N8AJ

open YM210
theorem solution :
    6 + 6 = 12 ∧
    6 * 2 = 12 ∧
    6 * 6 = 36 ∧
    12 + 36 = 48 ∧
    48 + 6 * 4 = 72 ∧
    66 + 48 = 114 := by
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

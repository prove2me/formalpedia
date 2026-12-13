-- Prove2me | solution 2 for OV98.sharp_lower_finite_base_19_to_26
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.19688+00:00
-- url     : https://prove2.me/submissions/1565ff7c-13d5-46d1-8836-b4a01b184eaa

import Mathlib
import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98
theorem solution :
    checkSharpLower 19 = true ∧ checkSharpLower 20 = true ∧ checkSharpLower 21 = true ∧
    checkSharpLower 22 = true ∧ checkSharpLower 23 = true ∧ checkSharpLower 24 = true ∧
    checkSharpLower 25 = true ∧ checkSharpLower 26 = true := by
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

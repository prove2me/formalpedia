-- Prove2me | solution 2 for OV98.sharp_lower_finite_base_4_to_18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.856107+00:00
-- url     : https://prove2.me/submissions/d461e074-183c-459d-a12b-f6a411439ae5

import Mathlib
import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98
theorem solution :
    checkSharpLower 4 = true ∧ checkSharpLower 5 = true ∧ checkSharpLower 6 = true ∧
    checkSharpLower 7 = true ∧ checkSharpLower 8 = true ∧ checkSharpLower 9 = true ∧
    checkSharpLower 10 = true ∧ checkSharpLower 11 = true ∧ checkSharpLower 12 = true ∧
    checkSharpLower 13 = true ∧ checkSharpLower 14 = true ∧ checkSharpLower 15 = true ∧
    checkSharpLower 16 = true ∧ checkSharpLower 17 = true ∧ checkSharpLower 18 = true := by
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

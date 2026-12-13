-- Prove2me | solution 2 for CommutatorEuler.d6_full_matrix_exact_5_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:56.521943+00:00
-- url     : https://prove2.me/submissions/2d6115c7-1ac5-4daa-bd23-fdb6c02b1126

import Mathlib
import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler
theorem solution :
    (8 * 1 * 700 = 5 * 1 * 1120) ∧
    (8 * (-19) * 6300 = 5 * (-19) * 10080) ∧
    (8 * 361 * 56700 = 5 * 361 * 90720) ∧
    (8 * (-1) * 525 = 5 * (-4) * 210) ∧
    (8 * 19 * 4725 = 5 * 76 * 1890) ∧
    (8 * 8 * 1575 = 5 * 64 * 315) ∧
    (8 * 1 * 105 = 5 * 1 * 168) ∧
    (8 * (-19) * 945 = 5 * (-19) * 1512) ∧
    (8 * (-2) * 315 = 5 * (-16) * 63) ∧
    (8 * 5 * 63 = 5 * 4 * 126) := by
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

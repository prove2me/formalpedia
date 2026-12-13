-- Prove2me | solution 2 for Conway99Terwilliger.srg99_krein_49_scaled_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:22.730799+00:00
-- url     : https://prove2.me/submissions/c9317db6-0479-4a8c-80b3-2e3413fef6df

import Mathlib
import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger
theorem solution :
    (1629 : Nat) > 0 ∧ (1188 : Nat) > 0 ∧ (968 : Nat) > 0 ∧
    (1458 : Nat) > 0 ∧ (649 : Nat) > 0 ∧
    (49 + 1629 + 968 : Nat) = 49 * 54 ∧
    (1188 + 1458 : Nat) = 49 * 54 ∧
    (968 + 1188 : Nat) = 49 * 44 ∧
    (49 + 1458 + 649 : Nat) = 49 * 44 ∧
    (44 * 1188 : Nat) = 54 * 968 ∧
    (44 * 1458 : Nat) = 54 * 1188 := by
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

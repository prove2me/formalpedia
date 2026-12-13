-- Prove2me | solution 2 for NonAbelianFourierCoxeterRicci.an_root_height_law
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:33.716487+00:00
-- url     : https://prove2.me/submissions/23f6949b-512b-4200-b742-4d6d5e732c62

import Mathlib
import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci
theorem solution (h : Int) (hh : 1 ≤ h) :
    3 + 2 * (h - 1) = 2 * h + 1 ∧
    3 ≤ 2 * h + 1 ∧
    (2 * h + 1 = 3 ↔ h = 1) := by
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

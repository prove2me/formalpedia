-- Prove2me | solution 2 for KPathNullityPyramids.thm3_p3_reduced_block_determinants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:56.125691+00:00
-- url     : https://prove2.me/submissions/ba64eaf9-4882-4e40-875b-5e55a0e6f003

import Mathlib
import Definitions.hex_7c.hex_46.Def_KPathNullityPyramidsCore_82W8A1

open KPathNullityPyramids
theorem solution (t : Int) :
    ((2 * t + 3) * 4 - (-7) * (-1) = 8 * t + 5) ∧
    ((2 * t + 1) * 3 - 1 * (-1) = 6 * t + 4) ∧
    ((2 * t + 1) * 2 - 1 * (-1) = 4 * t + 3) ∧
    ((2 * t + 2) * 2 - 1 * (-1) = 4 * t + 5) ∧
    ((2 * t + 3) * 3 - (-1) * (-1) = 6 * t + 8) ∧
    ((2 * t + 3) * 4 - (-1) * (-1) = 8 * t + 11) ∧
    ((2 * t + 3) * (2 * 2) - 1 * (1 * 2) + 1 * (0 - (-1) * 2) = 8 * t + 12) := by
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

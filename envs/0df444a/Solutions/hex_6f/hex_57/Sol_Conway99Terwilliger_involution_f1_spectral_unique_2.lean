-- Prove2me | solution 2 for Conway99Terwilliger.involution_f1_spectral_unique
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:52.842412+00:00
-- url     : https://prove2.me/submissions/37f4f22e-0fe5-4a9c-83ad-3b3fc80a9e86

import Mathlib
import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger
theorem solution :
    invSpecTwoEFlipList 1 = [98, 84, 70, 56, 42, 28, 14, 0] ∧
    2 * 1 * invP1 1 0 = 14 ∧
    (99 - 1 : Nat) / 2 = 49 ∧
    2 * (4 * 22 - 3 * 27 : Int) = 14 := by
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

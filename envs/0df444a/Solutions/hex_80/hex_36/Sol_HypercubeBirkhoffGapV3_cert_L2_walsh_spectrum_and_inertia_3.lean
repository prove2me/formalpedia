-- Prove2me | solution 3 for HypercubeBirkhoffGapV3.cert_L2_walsh_spectrum_and_inertia
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:09.997485+00:00
-- url     : https://prove2.me/submissions/6f208ab2-12d4-41cd-bf36-6eb745c94503

import Mathlib
import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3
theorem solution :
    kronEig 3 1 0 2 = 16 ∧ kronEig 3 1 1 2 = 8 ∧ kronEig 3 1 2 2 = 8 ∧ kronEig 3 1 3 2 = 4 ∧
    kronEig 1 3 0 2 = 16 ∧ kronEig 1 3 1 2 = -8 ∧ kronEig 1 3 2 2 = -8 ∧ kronEig 1 3 3 2 = 4 := by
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

-- Prove2me | solution 2 for TwoColorSu2DensityCerts.all_coupling_su2_ok
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:16.309617+00:00
-- url     : https://prove2.me/submissions/1d743e20-e97e-4def-8a2c-2d4c68b8e22e

import Mathlib
import Definitions.hex_3a.hex_c6.Def_TwoColorSu2DensityCerts_8S7RZ9

open TwoColorSu2DensityCerts
theorem solution : checkAllCouplingSU2 = true := by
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

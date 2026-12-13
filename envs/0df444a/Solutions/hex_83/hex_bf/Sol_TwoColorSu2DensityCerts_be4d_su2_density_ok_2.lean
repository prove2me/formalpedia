-- Prove2me | solution 2 for TwoColorSu2DensityCerts.be4d_su2_density_ok
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:16.242937+00:00
-- url     : https://prove2.me/submissions/83867b8e-8002-4735-bdcf-6bcc698e6e3b

import Mathlib
import Definitions.hex_3a.hex_c6.Def_TwoColorSu2DensityCerts_8S7RZ9

open TwoColorSu2DensityCerts
theorem solution : checkBE4DSU2Density = true := by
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

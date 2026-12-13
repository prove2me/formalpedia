-- Prove2me | solution 2 for TwoColorSu2DensityCerts.all_two_color_su2_certificates_ok
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:49.658271+00:00
-- url     : https://prove2.me/submissions/cf73136e-6176-4192-82d3-bd7a068c1cde

import Mathlib
import Definitions.hex_3a.hex_c6.Def_TwoColorSu2DensityCerts_8S7RZ9

open TwoColorSu2DensityCerts
theorem solution :
    checkAllCouplingSU2 = true ∧ checkExact1DSU2 = true ∧
    checkBE4DSU2Density = true ∧ checkSilverBlazeAndPauli = true := by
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

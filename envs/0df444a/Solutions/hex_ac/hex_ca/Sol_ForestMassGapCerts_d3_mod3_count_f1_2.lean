-- Prove2me | solution 2 for ForestMassGapCerts.d3_mod3_count_f1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:19:15.840246+00:00
-- url     : https://prove2.me/submissions/85a7d11e-7938-47c0-9830-f548eb778f43

import Mathlib
import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts
theorem solution : countD3PlaquettesWithF 1 = 54 := by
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

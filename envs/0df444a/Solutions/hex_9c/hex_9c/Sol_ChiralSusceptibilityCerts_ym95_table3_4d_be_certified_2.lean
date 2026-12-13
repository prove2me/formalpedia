-- Prove2me | solution 2 for ChiralSusceptibilityCerts.ym95_table3_4d_be_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:13.875096+00:00
-- url     : https://prove2.me/submissions/d5c45b3c-497a-457e-94dc-3fb025803f52

import Mathlib
import Definitions.hex_99.hex_be.Def_ChiralSusceptibilityCerts_9VXB5F

open ChiralSusceptibilityCerts
theorem solution : all4D table3 = true := by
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

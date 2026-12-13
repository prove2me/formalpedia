-- Prove2me | solution 3 for WindTurbineReversalV2.sam_nd_mn_exact_reversal_brackets
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:14.577671+00:00
-- url     : https://prove2.me/submissions/8cd09b76-76e5-4362-b939-edb83ced8d1c

import Mathlib
import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2
theorem solution :
    qLt ⟨-1336, 100, by decide⟩ qNdExact ∧ qLt qNdExact ⟨-1335, 100, by decide⟩ ∧
    qLt ⟨1697, 100, by decide⟩ qNdPlug ∧ qLt qNdPlug ⟨1698, 100, by decide⟩ ∧
    qLt ⟨-1325, 100, by decide⟩ qMnExact ∧ qLt qMnExact ⟨-1324, 100, by decide⟩ ∧
    qLt ⟨1504, 100, by decide⟩ qMnPlug ∧ qLt qMnPlug ⟨1505, 100, by decide⟩ := by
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

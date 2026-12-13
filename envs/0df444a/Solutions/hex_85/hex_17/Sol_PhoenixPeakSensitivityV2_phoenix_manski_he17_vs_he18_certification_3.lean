-- Prove2me | solution 3 for PhoenixPeakSensitivityV2.phoenix_manski_he17_vs_he18_certification
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:24.924908+00:00
-- url     : https://prove2.me/submissions/6b5ef7c1-e4ab-426d-9114-ab5b217da3af

import Mathlib
import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2
theorem solution :
    qLt ⟨49, 50, by decide⟩ qRatioHE16S ∧
    qLt ⟨2216, 10000, by decide⟩ (qSub ⟨49, 50, by decide⟩ qRatioHE17S) ∧
    qLt (qSub ⟨49, 50, by decide⟩ qRatioHE17S) ⟨2217, 10000, by decide⟩ ∧
    qLt ⟨1965, 10000, by decide⟩ (qSub ⟨49, 50, by decide⟩ qRatioHE20S) ∧
    qLt (qSub ⟨49, 50, by decide⟩ qRatioHE20S) ⟨1966, 10000, by decide⟩ := by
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

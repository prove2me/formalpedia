-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameLowCorrectionSplitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:22:36.703523+00:00
-- url     : https://prove2.me/submissions/60b2d5ae-1e9c-4072-be7e-5f33f1877bc3

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open MeasureTheory Filter

/-- Removing the positive WH correction gives the two required optional
inequalities. Before exercise the occupation is unchanged and the
correction decreases. Before cancellation the occupation decreases and
the correction is unchanged. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (G B : Ω → ℝ) (v c b : ℝ) (hc : 0 ≤ c)
    (hG : Integrable G P) (hB : Integrable B P) :
    let U := fun w => G w + c * B w
    (((∫ w, U w ∂P) = v+c*b) → (∫ w, B w ∂P) ≤ b → v ≤ ∫ w, G w ∂P) ∧
    (((∫ w, U w ∂P) ≤ v+c*b) → (∫ w, B w ∂P) = b → (∫ w, G w ∂P) ≤ v) := by
  intro U
  have he : (∫ w, U w ∂P) = (∫ w, G w ∂P) + c*(∫ w, B w ∂P) := by
    change (∫ w, G w + c*B w ∂P) = _
    rw [integral_add hG (hB.const_mul _),integral_const_mul]
  refine ⟨fun hU h => ?_, fun hU h => ?_⟩ <;> rw [he] at hU
  · linarith [mul_le_mul_of_nonneg_left h hc]
  · rwa [h,add_le_add_iff_right] at hU

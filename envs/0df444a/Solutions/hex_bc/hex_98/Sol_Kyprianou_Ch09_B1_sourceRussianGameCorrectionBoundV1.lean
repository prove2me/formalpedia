-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameCorrectionBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:22:14.807304+00:00
-- url     : https://prove2.me/submissions/2c064ebe-2826-41fb-9b08-fa61a7b48bec

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option autoImplicit false
open MeasureTheory Filter

/-- The arbitrary-barrier WH correction is the Esscher density multiplied
by an exponential penalty for the rising running maximum. Its expectation
cannot increase, and stays equal while the maximum is frozen. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B M : Ω → ℝ) (x φ : ℝ) (hφ : 1 ≤ φ)
    (hB : Integrable B P) (hB0 : ∀ᵐ w ∂P, 0 ≤ B w)
    (hM : AEMeasurable M P) (hMx : ∀ᵐ w ∂P, x ≤ M w)
    (hAvg : (∫ w, B w ∂P) = 1) :
    let R := fun w => B w * Real.exp ((1-φ)*M w)
    Integrable R P ∧ (∫ w, R w ∂P) ≤ Real.exp ((1-φ)*x) ∧
      ((M =ᵐ[P] (fun _ => x)) → (∫ w, R w ∂P) = Real.exp ((1-φ)*x)) := by
  intro R
  let b := Real.exp ((1-φ)*x)
  have hR0 : ∀ᵐ w ∂P, 0 ≤ R w :=
    hB0.mono (fun w h => mul_nonneg h (Real.exp_nonneg _))
  have hDom : ∀ᵐ w ∂P, R w ≤ B w * b := by
    filter_upwards [hB0,hMx] with w h0 hx
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hφ))) h0
  have hIb : Integrable (fun w => B w * b) P := hB.mul_const _
  have hRi : Integrable R P := by
    apply Integrable.mono' hIb (hB.aemeasurable.mul (Real.continuous_exp.measurable.comp_aemeasurable
      (hM.const_mul _))).aestronglyMeasurable
    filter_upwards [hR0,hDom] with w h0 hbd
    change ‖R w‖ ≤ B w*b
    rw [Real.norm_of_nonneg h0]
    exact hbd
  have hb : (∫ w, B w*b ∂P) = b := by rw [integral_mul_const,hAvg,one_mul]
  refine ⟨hRi,(integral_mono_ae hRi hIb hDom).trans_eq hb,?_⟩
  intro he
  change (∫ w, R w ∂P) = b
  rw [← hb]
  apply integral_congr_ae
  filter_upwards [he] with w hw
  change B w * Real.exp ((1-φ)*M w) = B w*b
  rw [hw]

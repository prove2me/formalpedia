-- Prove2me | solution 1 for Mata2024.Bridges.weightedTailCashLower
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:36:21.984571+00:00
-- url     : https://prove2.me/submissions/24495886-f576-47fd-bae4-d6c9d69700f8

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (w : A → ℝ) (hw : Measurable w) (h0 : ∀ a, 0 ≤ w a) (h1 : ∀ a, w a ≤ 1)
    (L R : A → ℝ≥0∞) (hL : Measurable L) (hR : Measurable R)
    (hl : (∫⁻ a, ENNReal.ofReal (w a)*L a ∂μ) < ⊤)
    (hr : (∫⁻ a, ENNReal.ofReal (w a)*R a ∂μ) < ⊤) (β : ℝ)
    (v : A → ℝ) (hv : Integrable (fun a => w a*v a) μ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ᵐ a ∂μ, v a-ε ≤ (L a).toReal-β*(R a).toReal) :
    (∫ a,w a*v a ∂μ)-ε*(μ univ).toReal ≤
      (∫⁻ a,ENNReal.ofReal (w a)*L a ∂μ).toReal-β*(∫⁻ a,ENNReal.ofReal (w a)*R a ∂μ).toReal := by
  have mL : AEMeasurable (fun a => ENNReal.ofReal (w a)*L a) μ :=
    ((ENNReal.measurable_ofReal.comp hw).mul hL).aemeasurable
  have mR : AEMeasurable (fun a => ENNReal.ofReal (w a)*R a) μ :=
    ((ENNReal.measurable_ofReal.comp hw).mul hR).aemeasurable
  have eL := integral_toReal mL (ae_lt_top' mL hl.ne)
  have eR := integral_toReal mR (ae_lt_top' mR hr.ne)
  have iL := integrable_toReal_of_lintegral_ne_top mL hl.ne
  have iR := integrable_toReal_of_lintegral_ne_top mR hr.ne
  have cv : ∀ (M : A → ℝ≥0∞) a, (ENNReal.ofReal (w a) * M a).toReal = w a * (M a).toReal := by
    intro M a; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 a)]
  simp only [cv] at eL eR iL iR
  rw [← eL, ← eR, ← integral_const_mul, ← integral_sub iL (iR.const_mul β)]
  have hc : (∫ a, w a * v a ∂μ) - ε * (μ univ).toReal = ∫ a, (w a * v a - ε) ∂μ := by
    rw [integral_sub hv (integrable_const ε), integral_const, smul_eq_mul, measureReal_def]
    ring
  rw [hc]
  refine integral_mono_ae (hv.sub (integrable_const ε)) (iL.sub (iR.const_mul β)) ?_
  filter_upwards [h] with a ha
  have h3 := mul_le_mul_of_nonneg_left ha (h0 a)
  have h2 : w a * ε ≤ ε := by nlinarith [h1 a, hε]
  show w a * v a - ε ≤ w a * (L a).toReal - β * (w a * (R a).toReal)
  have e1 : w a * (v a - ε) = w a * v a - w a * ε := by ring
  have e2 : w a * ((L a).toReal - β * (R a).toReal) = w a * (L a).toReal - β * (w a * (R a).toReal) := by ring
  linarith

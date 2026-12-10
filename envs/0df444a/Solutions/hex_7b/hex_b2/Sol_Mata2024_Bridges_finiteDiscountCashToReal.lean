-- Prove2me | solution 1 for Mata2024.Bridges.finiteDiscountCashToReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:32:56.320044+00:00
-- url     : https://prove2.me/submissions/0f0c8b87-a07f-4053-981b-8c0d65baff27

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A)
    (w : A → ℝ) (hw : Measurable w) (h0 : ∀ a, 0 ≤ w a)
    (L R : A → ℝ≥0∞) (hL : Measurable L) (hR : Measurable R)
    (hl : (∫⁻ a, ENNReal.ofReal (w a)*L a ∂μ) < ⊤)
    (hr : (∫⁻ a, ENNReal.ofReal (w a)*R a ∂μ) < ⊤) (β : ℝ) :
    Integrable (fun a => w a*((L a).toReal-β*(R a).toReal)) μ ∧
    (∫⁻ a,ENNReal.ofReal (w a)*L a ∂μ).toReal-β*(∫⁻ a,ENNReal.ofReal (w a)*R a ∂μ).toReal =
      ∫ a,w a*((L a).toReal-β*(R a).toReal) ∂μ := by
  have hwm : Measurable fun a => ENNReal.ofReal (w a) := ENNReal.measurable_ofReal.comp hw
  have hFm : Measurable fun a => ENNReal.ofReal (w a) * L a := hwm.mul hL
  have hGm : Measurable fun a => ENNReal.ofReal (w a) * R a := hwm.mul hR
  have hFi : Integrable (fun a => (ENNReal.ofReal (w a) * L a).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hl.ne
  have hGi : Integrable (fun a => (ENNReal.ofReal (w a) * R a).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hr.ne
  have hFint := integral_toReal hFm.aemeasurable (ae_lt_top hFm hl.ne)
  have hGint := integral_toReal hGm.aemeasurable (ae_lt_top hGm hr.ne)
  have key : ∀ a, w a*((L a).toReal-β*(R a).toReal) =
      (ENNReal.ofReal (w a) * L a).toReal - β * (ENNReal.ofReal (w a) * R a).toReal := by
    intro a
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 a)]
    ring
  simp_rw [key]
  refine ⟨hFi.sub (hGi.const_mul β), ?_⟩
  rw [integral_sub hFi (hGi.const_mul β), integral_const_mul, hFint, hGint]

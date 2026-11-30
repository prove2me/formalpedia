-- Prove2me | solution 1 for lintegral_image_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:18:05.68122+00:00
-- url     : https://prove2.me/submissions/8555adfe-6fbf-4255-b28c-2881381aedc1

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution {Ω : Set ℂ} (hΩ : IsOpen Ω) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ Ω) (hinj : InjOn Φ Ω) (g : ℂ → ENNReal) :
    ∫⁻ w in Φ '' Ω, g w = ∫⁻ z in Ω, ENNReal.ofReal (‖deriv Φ z‖ ^ 2) * g (Φ z) := by
  have hf' : ∀ z ∈ Ω, HasFDerivWithinAt Φ
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Φ z)).restrictScalars ℝ) Ω z :=
    fun z hz => ((hΦ.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hΩ.measurableSet hf' hinj g]
  refine setLIntegral_congr_fun hΩ.measurableSet fun z _ => ?_
  congr 2
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars]
  simp [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

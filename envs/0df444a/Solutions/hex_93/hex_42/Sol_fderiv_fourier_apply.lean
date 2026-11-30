-- Prove2me | solution 1 for fderiv_fourier_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:40.093131+00:00
-- url     : https://prove2.me/submissions/3a19bfcc-50fe-4c75-91af-2f41195048cb

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {H : ℂ → ℂ} (hH : Integrable H)
    (hH1 : Integrable fun ξ => ‖ξ‖ * ‖H ξ‖) (z v : ℂ) :
    fderiv ℝ (𝓕 H) z v = 𝓕 (fun ξ => (-(2 * π * I) * (⟪ξ, v⟫_ℝ : ℂ)) * H ξ) z := by
  rw [Real.fderiv_fourier hH hH1, Real.fourier_continuousLinearMap_apply]
  · refine congrArg (fun f : ℂ → ℂ => 𝓕 f z) (funext fun ξ => ?_)
    simp only [VectorFourier.fourierSMulRight_apply, smul_eq_mul, Complex.real_smul]
    rw [show ((innerSL ℝ) ξ) v = ⟪ξ, v⟫_ℝ from rfl]
    ring
  · refine (hH1.const_mul (2 * π * ‖innerSL ℝ (E := ℂ)‖)).mono'
      (hH.1.fourierSMulRight (L := innerSL ℝ)) (Eventually.of_forall fun ξ => ?_)
    exact (VectorFourier.norm_fourierSMulRight_le _ _ _).trans (le_of_eq (by ring))

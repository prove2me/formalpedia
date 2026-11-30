-- Prove2me | solution 1 for continuous_coefAng
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:52:37.169776+00:00
-- url     : https://prove2.me/submissions/b6bfb5dc-b375-4a1e-ba7e-f6a1f5143a8f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {r : ℝ}
    (hr : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U) : Continuous (coefAng F k r) := by
  have hdF : ContinuousOn (deriv F) U := (hF.deriv hU).continuousOn
  have hγ : Continuous fun θ : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
  have hd : Continuous fun θ : ℝ => dAng F r θ := by
    unfold dAng
    exact (continuous_const.mul (by fun_prop)).mul (hdF.comp_continuous hγ hr)
  unfold coefAng
  have h1 : Continuous fun θ => ((dAng F r θ).re : ℂ) :=
    continuous_ofReal.comp (continuous_re.comp hd)
  have h2 : Continuous fun θ => ((dAng F r θ).im : ℂ) :=
    continuous_ofReal.comp (continuous_im.comp hd)
  exact (h1.smul continuous_const).add (h2.smul continuous_const)

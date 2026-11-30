-- Prove2me | solution 1 for continuousOn_coefRad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:52:37.672384+00:00
-- url     : https://prove2.me/submissions/e4718c8d-1933-474c-9bf9-130b1befb3df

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
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hseg : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) ∈ U) : ContinuousOn (coefRad F k) (Ico 0 1) := by
  have hdF : ContinuousOn (deriv F) U := (hF.deriv hU).continuousOn
  have hd : ContinuousOn (fun r : ℝ => deriv F r) (Ico 0 1) :=
    hdF.comp continuous_ofReal.continuousOn hseg
  unfold coefRad
  have h1 : ContinuousOn (fun r : ℝ => ((deriv F r).re : ℂ)) (Ico 0 1) :=
    continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn hd)
  have h2 : ContinuousOn (fun r : ℝ => ((deriv F r).im : ℂ)) (Ico 0 1) :=
    continuous_ofReal.comp_continuousOn (continuous_im.comp_continuousOn hd)
  exact (h1.smul continuousOn_const).add (h2.smul continuousOn_const)

-- Prove2me | solution 1 for Auto.aux_gaussianBumpEstimate_iteratedDeriv_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:49:01.601235+00:00
-- url     : https://prove2.me/submissions/02df0afa-e612-4d66-bdda-becd5eb1c9d1

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (n + 1) f) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => (f y : ℂ)) x =
      ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    have hfprev : ContDiff ℝ (n + 1) f := by
      apply hf.of_le
      norm_num
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun y : ℝ => (f y : ℂ)) =
        fun y : ℝ => ((iteratedDeriv n f y : ℝ) : ℂ) := by
      funext y
      exact ih f hfprev y
    rw [hfun]
    have hderiv : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
      rw [iteratedDeriv_succ]
      exact (hfprev.differentiable_iteratedDeriv' n).differentiableAt.hasDerivAt
    simpa using ((hasDerivAt_const x Complex.ofRealCLM).clm_apply hderiv).deriv
end Auto

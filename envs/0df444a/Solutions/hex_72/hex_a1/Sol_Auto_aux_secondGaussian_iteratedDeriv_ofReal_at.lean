-- Prove2me | solution 1 for Auto.aux_secondGaussian_iteratedDeriv_ofReal_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:56:14.706422+00:00
-- url     : https://prove2.me/submissions/eb9fd481-7339-4f39-b579-2d6fc637c36b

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
theorem _root_.solution (n : ℕ) (f : ℝ → ℝ) (x : ℝ)
    (hf : ContDiffAt ℝ (n + 1) f x) :
    iteratedDeriv n (fun y : ℝ => (f y : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun y : ℝ => (f y : ℂ)) =ᶠ[nhds x]
          fun y : ℝ => ((iteratedDeriv n f y : ℝ) : ℂ) := by
        filter_upwards [hf.eventually (by simp)] with y hy
        exact ih f y (hy.of_le (by simp))
      rw [hfun.deriv_eq]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) x := by
        simpa only [iteratedDerivWithin_univ, differentiableWithinAt_univ] using
          hf.differentiableWithinAt_iteratedDerivWithin
            (by norm_cast; omega) (by simp)
      have hderiv : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
        rw [iteratedDeriv_succ]
        exact hdiff.hasDerivAt
      simpa using ((hasDerivAt_const x Complex.ofRealCLM).clm_apply hderiv).deriv
end Auto

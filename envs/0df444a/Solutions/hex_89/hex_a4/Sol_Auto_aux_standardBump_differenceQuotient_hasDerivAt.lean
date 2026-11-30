-- Prove2me | solution 1 for Auto.aux_standardBump_differenceQuotient_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:29:56.021944+00:00
-- url     : https://prove2.me/submissions/9355da0f-ab59-451a-b293-6ce2aaad28b9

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
theorem _root_.solution
    (f f' : ℝ → ℝ) (rho x : ℝ) (hderiv : ∀ z, HasDerivAt f (f' z) z) :
    HasDerivAt
      (fun y : ℝ => (f (y + rho) - f (y - rho)) / (2 * rho))
      ((f' (x + rho) - f' (x - rho)) / (2 * rho)) x := by
  have hplus : HasDerivAt (fun y : ℝ => f (y + rho)) (f' (x + rho)) x := by
    simpa [Function.comp_def] using
      (hderiv (x + rho)).comp x ((hasDerivAt_id x).add_const rho)
  have hminus : HasDerivAt (fun y : ℝ => f (y - rho)) (f' (x - rho)) x := by
    simpa [Function.comp_def] using
      (hderiv (x - rho)).comp x ((hasDerivAt_id x).sub_const rho)
  exact (hplus.sub hminus).div_const (2 * rho)
end Auto

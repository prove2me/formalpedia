-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_gaussianDifference_rpow_continuousAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:30:09.109012+00:00
-- url     : https://prove2.me/submissions/f95219ee-70e4-4a04-b2cb-ca628bf95140

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_79.hex_fb.Thm_Auto_aux_gaussianBumpDecomposition_gaussianDifference_pos
public import Theorems.hex_9c.hex_13.Thm_Auto_gaussian_continuous


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {a b nu x : ℝ}
    (ha : 0 < a) (hab : 2 * a ≤ b) (hx : x ≠ 0) :
    ContinuousAt (fun y : ℝ =>
      ((Auto.gaussian (a * y) - Auto.gaussian (b * y)) ^ nu : ℝ)) x := by
  have hdiff : ContinuousAt
      (fun y : ℝ => Auto.gaussian (a * y) - Auto.gaussian (b * y)) x :=
    ((gaussian_continuous.comp (by fun_prop)).sub
      (gaussian_continuous.comp (by fun_prop))).continuousAt
  have houter := Real.continuousAt_rpow_const
    (Auto.gaussian (a * x) - Auto.gaussian (b * x)) nu
    (Or.inl (ne_of_gt (aux_gaussianBumpDecomposition_gaussianDifference_pos ha hab hx)))
  simpa only [Function.comp_def] using houter.comp
    (f := fun y : ℝ => Auto.gaussian (a * y) - Auto.gaussian (b * y)) hdiff
end Auto

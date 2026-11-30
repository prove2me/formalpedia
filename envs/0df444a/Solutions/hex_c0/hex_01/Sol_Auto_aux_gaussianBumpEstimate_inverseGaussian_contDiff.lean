-- Prove2me | solution 1 for Auto.aux_gaussianBumpEstimate_inverseGaussian_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:34:55.34813+00:00
-- url     : https://prove2.me/submissions/99fab74e-adbf-4021-af6a-088b4f86fce5

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4d.hex_d0.Thm_Auto_aux_gaussianEstimate_inverseGaussian

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    ContDiff ℝ (n + 1) (fun x : ℝ => (Auto.gaussian x)⁻¹) := by
  rw [show (fun x : ℝ => (Auto.gaussian x)⁻¹) =
      fun x : ℝ => Real.exp (Real.pi * x ^ 2) by
    funext x
    exact aux_gaussianEstimate_inverseGaussian x]
  fun_prop
end Auto

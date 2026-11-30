-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_inverseGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:28:41.043565+00:00
-- url     : https://prove2.me/submissions/002033ef-0d47-46a5-be50-827f49d5b422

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
theorem _root_.solution (x : ℝ) :
    (Auto.gaussian x)⁻¹ = Real.exp (Real.pi * x ^ 2) := by
  unfold Auto.gaussian
  rw [← Real.exp_neg]
  congr 1
  ring
end Auto

-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_varRho1Frequency_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:31:51.446973+00:00
-- url     : https://prove2.me/submissions/912402fa-2d15-48f7-8c24-8de122d4d811

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_16.hex_ea.Thm_Auto_aux_gaussianBumpDecomposition_inverseGaussianScaled_continuous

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
    (phiHat : ℝ → ℂ) (hphi : Continuous phiHat) (muMinus lambdaPlus nu : ℝ) :
    Continuous (fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu) := by
  change Continuous (fun x : ℝ => -
    ((Auto.gaussian (muMinus * Real.sqrt |nu| * x) : ℂ)⁻¹ *
      phiHat (lambdaPlus * x)))
  exact ((aux_gaussianBumpDecomposition_inverseGaussianScaled_continuous
    (muMinus * Real.sqrt |nu|)).mul (hphi.comp (by fun_prop))).neg
end Auto

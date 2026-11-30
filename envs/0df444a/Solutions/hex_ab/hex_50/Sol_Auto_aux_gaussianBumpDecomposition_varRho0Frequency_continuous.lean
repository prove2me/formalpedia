-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_varRho0Frequency_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:30:55.341524+00:00
-- url     : https://prove2.me/submissions/73c83d95-9671-4f15-80f6-28f0d94a721e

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
    (phiHat : ℝ → ℂ) (hphi : Continuous phiHat) (muMinus lambdaMinus nu : ℝ) :
    Continuous (fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu) := by
  change Continuous (fun x : ℝ =>
    (Auto.gaussian (muMinus * Real.sqrt |nu| * x) : ℂ)⁻¹ *
      phiHat (lambdaMinus * x))
  exact (aux_gaussianBumpDecomposition_inverseGaussianScaled_continuous
    (muMinus * Real.sqrt |nu|)).mul (hphi.comp (by fun_prop))
end Auto

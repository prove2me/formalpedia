-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_varRho2Frequency_compactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:38:02.075817+00:00
-- url     : https://prove2.me/submissions/6932bdba-c0a3-4411-9bc4-c8ccfd19975a

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_cc.hex_36.Thm_Auto_aux_gaussianBumpDecomposition_phiDifference_compactSupport

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (phiHat : ℝ → ℂ)
    {lambdaMinus lambdaPlus : ℝ} (hlambdaMinus : 0 < lambdaMinus)
    (hlambdaPlus : 0 < lambdaPlus) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (muMinus muPlus nu : ℝ) :
    HasCompactSupport
      (fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) := by
  have hD := aux_gaussianBumpDecomposition_phiDifference_compactSupport
    phiHat hlambdaMinus hlambdaPlus hsupp
  change HasCompactSupport (((fun xi : ℝ =>
    (Auto.gaussian (muMinus * Real.sqrt |nu| * xi) : ℂ)⁻¹) *
      (fun xi : ℝ => phiHat (lambdaMinus * xi) - phiHat (lambdaPlus * xi))) *
      fun xi : ℝ =>
        (((1 - Auto.gaussian
          (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) * xi)) ^ nu - 1 : ℝ) : ℂ))
  exact (hD.mul_left).mul_right
end Auto

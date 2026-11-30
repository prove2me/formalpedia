-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_varRho1Frequency_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:13:12.341942+00:00
-- url     : https://prove2.me/submissions/d9fdda01-afc6-47fb-8088-7698cfb13289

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
theorem _root_.solution (phiHat : ℝ → ℂ)
    (muMinus lambdaPlus nu : ℝ) (hlambdaPlus : lambdaPlus ≠ 0) :
    (fun xi : ℝ => -gaussianBumpQuotient
      (muMinus * Real.sqrt |nu| / lambdaPlus) phiHat (lambdaPlus * xi)) =
      fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu := by
  funext xi
  have harg :
      (muMinus * Real.sqrt |nu| / lambdaPlus) * (lambdaPlus * xi) =
        muMinus * Real.sqrt |nu| * xi := by
    field_simp
  simp only [gaussianBumpQuotient, fourScaleGaussianVarRho1Frequency]
  rw [harg]
  simp
end Auto

-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_varRho2Frequency_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:13:38.155624+00:00
-- url     : https://prove2.me/submissions/4bf3d69d-4f98-4191-a0c1-0fd30f56ae55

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
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ) (hlambdaPlus : lambdaPlus ≠ 0) :
    (fun xi : ℝ => secondGaussianMultiplier phiHat
      (muMinus * Real.sqrt |nu| / lambdaPlus) (lambdaMinus / lambdaPlus)
      (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) / lambdaPlus) nu (lambdaPlus * xi)) =
      fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu := by
  funext xi
  have hmu :
      (muMinus * Real.sqrt |nu| / lambdaPlus) * (lambdaPlus * xi) =
        muMinus * Real.sqrt |nu| * xi := by
    field_simp
  have hlambda : (lambdaMinus / lambdaPlus) * (lambdaPlus * xi) = lambdaMinus * xi := by
    field_simp
  have ht :
      (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) / lambdaPlus) * (lambdaPlus * xi) =
        Real.sqrt (muPlus ^ 2 - muMinus ^ 2) * xi := by
    field_simp
  simp only [secondGaussianMultiplier, aux_secondGaussianQ, aux_secondGaussianS,
    fourScaleGaussianVarRho2Frequency, Pi.mul_apply]
  rw [hmu, hlambda, ht]
  simp
end Auto

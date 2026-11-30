-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_frequency_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:22:39.201238+00:00
-- url     : https://prove2.me/submissions/25214063-433d-4228-9788-05d4602d422b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8f.hex_1c.Thm_Auto_aux_gaussianBumpDecomposition_gaussianDifference_rpow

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
    {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ muPlus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu =
      fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu +
        fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu +
          fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu := by
  funext xi
  have hmu : muMinus < muPlus := by
    have : 2 * muMinus ≤ muPlus := hscales.1.trans (hscales.2.1.trans hscales.2.2)
    linarith
  have hrad : 0 ≤ muPlus ^ 2 - muMinus ^ 2 := by nlinarith
  have hfactorReal := aux_gaussianBumpDecomposition_gaussianDifference_rpow
    (a := muMinus) (b := muPlus) (nu := nu) (x := xi) hrad hnu.2.le
  have hfactor :
      (Real.rpow (Auto.gaussian (muMinus * xi) - Auto.gaussian (muPlus * xi)) nu : ℂ) =
        (Auto.gaussian (muMinus * Real.sqrt |nu| * xi) : ℂ)⁻¹ *
          ((Real.rpow
            (1 - Auto.gaussian
              (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) * xi)) nu : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact congrArg (fun z : ℝ => (z : ℂ)) hfactorReal
  change
    (phiHat (lambdaMinus * xi) - phiHat (lambdaPlus * xi)) *
        (Real.rpow
          (Auto.gaussian (muMinus * xi) - Auto.gaussian (muPlus * xi)) nu : ℂ) =
      (Auto.gaussian (muMinus * Real.sqrt |nu| * xi) : ℂ)⁻¹ * phiHat (lambdaMinus * xi) +
        -((Auto.gaussian (muMinus * Real.sqrt |nu| * xi) : ℂ)⁻¹ *
          phiHat (lambdaPlus * xi)) +
          (Auto.gaussian (muMinus * Real.sqrt |nu| * xi) : ℂ)⁻¹ *
            (phiHat (lambdaMinus * xi) - phiHat (lambdaPlus * xi)) *
              (((Real.rpow
                (1 - Auto.gaussian
                  (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) * xi)) nu : ℝ) - 1 : ℝ) : ℂ)
  rw [hfactor]
  push_cast
  ring
end Auto

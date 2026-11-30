-- Prove2me | solution 1 for Auto.aux_fourScaleFrequency_mul_sqrt_sq_eq_phiDifference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:02:08.344638+00:00
-- url     : https://prove2.me/submissions/518e98e1-bbb5-47cb-af9e-9069e6333e33

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_30.hex_2f.Thm_Auto_aux_fourScale_rpow_neg_one_mul_sqrt_sq_cancel
public import Theorems.hex_ec.hex_0b.Thm_Auto_aux_diagonalSquareRootFrequency_nonneg
public import Theorems.hex_79.hex_fb.Thm_Auto_aux_gaussianBumpDecomposition_gaussianDifference_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (phiHat : ℝ → ℂ) (muMinus muPlus lambdaMinus lambdaPlus u : ℝ)
    (hmuMinus : 0 < muMinus) (hmuScale : 2 * muMinus ≤ muPlus) :
    fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus (-1 : ℝ) u *
      (Real.sqrt (Auto.gaussian (muMinus * u) -
        Auto.gaussian (muPlus * u)) : ℂ) *
      (Real.sqrt (Auto.gaussian (muMinus * u) -
        Auto.gaussian (muPlus * u)) : ℂ) =
      phiHat (lambdaMinus * u) - phiHat (lambdaPlus * u) := by
  let g : ℝ := Auto.gaussian (muMinus * u) -
    Auto.gaussian (muPlus * u)
  let c : ℂ := phiHat (lambdaMinus * u) - phiHat (lambdaPlus * u)
  have hg : 0 ≤ g := by
    dsimp [g]
    exact aux_diagonalSquareRootFrequency_nonneg (by linarith) hmuScale u
  have hzero : g = 0 → c = 0 := by
    intro hgzero
    by_cases hu : u = 0
    · simp [c, hu]
    · exfalso
      have hpos := aux_gaussianBumpDecomposition_gaussianDifference_pos
        hmuMinus hmuScale hu
      exact (ne_of_gt hpos) hgzero
  change (c * ((g ^ (-1 : ℝ) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) * (Real.sqrt g : ℂ) = c
  exact aux_fourScale_rpow_neg_one_mul_sqrt_sq_cancel c g hg hzero
end Auto

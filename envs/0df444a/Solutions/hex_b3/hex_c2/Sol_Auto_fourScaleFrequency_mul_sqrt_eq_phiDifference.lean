-- Prove2me | solution 1 for Auto.fourScaleFrequency_mul_sqrt_eq_phiDifference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:01:35.20723+00:00
-- url     : https://prove2.me/submissions/fe374135-748b-4781-8fa7-554c68927b8a

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_59.hex_95.Thm_Auto_fourScale_rpow_sqrt_cancel
public import Theorems.hex_ec.hex_0b.Thm_Auto_aux_diagonalSquareRootFrequency_nonneg
public import Theorems.hex_79.hex_fb.Thm_Auto_aux_gaussianBumpDecomposition_gaussianDifference_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (phiHat : ℝ → ℂ) (muMinus muPlus lambdaMinus lambdaPlus u : ℝ)
    (hmuMinus : 0 < muMinus) (hmuScale : 2 * muMinus ≤ muPlus) :
    fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus
        (-(1 / 2 : ℝ)) u *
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
  change (c * ((g ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) = c
  exact fourScale_rpow_sqrt_cancel c g hg hzero
end Auto

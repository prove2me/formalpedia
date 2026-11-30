-- Prove2me | solution 1 for Auto.lMultiplier_eq_nMultiplier_diagonalConvolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:21.414156+00:00
-- url     : https://prove2.me/submissions/5f77751f-4029-4526-a109-cf9d678a648a

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_6d.hex_59.Thm_Auto_sigmaMultiplier_memW0
public import Theorems.hex_75.hex_08.Thm_Auto_aux_realConvolution_nRho_sigma_vertical_eq
public import Theorems.hex_7b.hex_d8.Thm_Auto_aux_realConvolution_nRho_sigma_positive_eq
public import Theorems.hex_67.hex_d8.Thm_Auto_aux_realConvolution_nRho_sigma_negative_eq
public import Theorems.hex_d6.hex_c6.Thm_Auto_aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (hk : γ.k < n - 1) :
    lMultiplier γ ι i j = fun v =>
      ∫ p : ℝ, nMultiplier γ hkn ι i j (v.1 - p, v.2 - p) * sigmaMultiplier γ ι i j p := by
  funext v
  by_cases hzero : ι.1.1 = 0
  · exact aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction
      γ hkn ι i j v (sigmaMultiplier γ ι i j)
      (fun x => standardBumpRescale (γ.scales i 1 (j + ι.1.2 - 1)) x -
        standardBumpRescale (γ.scales i 1 (j + ι.1.2)) x)
      (sigmaMultiplier_memW0 γ ι i j)
      (by simp [lMultiplier, hzero])
      (aux_realConvolution_nRho_sigma_vertical_eq γ hkn ι i j hzero hk)
  · by_cases hpositive : 0 < ι.1.1
    · exact aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction
        γ hkn ι i j v (sigmaMultiplier γ ι i j)
        (fun x => standardBumpRescale ((2 : ℝ) ^ (ι.1.1 - 1) *
          γ.scales i 1 (j + (geometricDelta γ : ℤ))) x -
          standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
            γ.scales i 1 (j + (geometricDelta γ : ℤ))) x)
        (sigmaMultiplier_memW0 γ ι i j)
        (by simp [lMultiplier, hzero, hpositive])
        (aux_realConvolution_nRho_sigma_positive_eq γ hkn ι i j hzero hpositive hk)
    · have hnegative : ι.1.1 < 0 := by omega
      exact aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction
        γ hkn ι i j v (sigmaMultiplier γ ι i j)
        (fun x => standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
          γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) x -
          standardBumpRescale ((2 : ℝ) ^ (ι.1.1 + 1) *
            γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) x)
        (sigmaMultiplier_memW0 γ ι i j)
        (by simp [lMultiplier, hzero, hpositive])
        (aux_realConvolution_nRho_sigma_negative_eq γ hkn ι i j hzero hnegative hk)
end Auto

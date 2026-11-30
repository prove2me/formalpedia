-- Prove2me | solution 1 for Auto.aux_hKernelGaussianBound_orientation_one_of_sBounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:28.229588+00:00
-- url     : https://prove2.me/submissions/e6015239-f56a-483c-9d92-11cc43329eb4

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_f8.hex_a7.Thm_Auto_aux_abs_hMultiplier_le
public import Theorems.hex_96.hex_7f.Thm_Auto_aux_abs_mul_le_four_products
public import Theorems.hex_d0.hex_14.Thm_Auto_aux_twoDimensionalGaussian_le_gaussianBumpProduct
public import Theorems.hex_86.hex_fc.Thm_Auto_aux_sixTermKernelMajorant
public import Theorems.hex_53.hex_6f.Thm_Auto_aux_C_diagonalSquareRoot_two_nonneg
public import Theorems.hex_30.hex_eb.Thm_Auto_aux_hKernelShiftedScale_spaced
public import Theorems.hex_43.hex_ff.Thm_Auto_aux_hKernelGaussianMultiset_valid
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (horientation : γ.orientation i ≠ 0)
    (hs : ∀ (j : ℤ) (x : ℝ), |sMultiplier γ i j x| ≤
      2 * C_diagonalSquareRoot 2 *
        (scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) x +
          scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) x)) :
    aux_HKernelGaussianBound γ i (aux_hKernelGaussianMultiset γ i) := by
  refine ⟨aux_hKernelGaussianMultiset_valid γ i,
    aux_hKernelGaussianMultiset_card γ i, ?_⟩
  intro v j
  let u₀ : ℝ := scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) v.1
  let u₁ : ℝ := scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) v.1
  let w₀ : ℝ := scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) v.2
  let w₁ : ℝ := scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) v.2
  let S : ℝ := u₀ * w₀ + u₀ * w₁ + u₁ * w₀ + u₁ * w₁
  let r₀ : ℝ :=
    scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 0 j) (W 1 v).1 *
      scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) (W 1 v).2
  let r₁ : ℝ :=
    scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 0 j) (W 1 v).1 *
      scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) (W 1 v).2
  have hu₀ : 0 ≤ u₀ := by
    dsimp [u₀]
    exact aux_scaledBracketBump_nonneg 2
      ((aux_hKernelShiftedScale_spaced γ i 0 1 j).1) _
  have hu₁ : 0 ≤ u₁ := by
    dsimp [u₁]
    exact aux_scaledBracketBump_nonneg 2
      ((aux_hKernelShiftedScale_spaced γ i 1 1 j).1) _
  have hw₀ : 0 ≤ w₀ := by
    dsimp [w₀]
    exact aux_scaledBracketBump_nonneg 2
      ((aux_hKernelShiftedScale_spaced γ i 0 1 j).1) _
  have hw₁ : 0 ≤ w₁ := by
    dsimp [w₁]
    exact aux_scaledBracketBump_nonneg 2
      ((aux_hKernelShiftedScale_spaced γ i 1 1 j).1) _
  have hr₀ : 0 ≤ r₀ := by
    dsimp [r₀]
    exact mul_nonneg
      (aux_scaledBracketBump_nonneg 2
        ((aux_hKernelShiftedScale_spaced γ i 0 0 j).1) _)
      (aux_scaledBracketBump_nonneg 2
        ((aux_hKernelShiftedScale_spaced γ i 0 1 j).1) _)
  have hr₁ : 0 ≤ r₁ := by
    dsimp [r₁]
    exact mul_nonneg
      (aux_scaledBracketBump_nonneg 2
        ((aux_hKernelShiftedScale_spaced γ i 1 0 j).1) _)
      (aux_scaledBracketBump_nonneg 2
        ((aux_hKernelShiftedScale_spaced γ i 1 1 j).1) _)
  have hS : 0 ≤ S := by
    dsimp [S]
    nlinarith [mul_nonneg hu₀ hw₀, mul_nonneg hu₀ hw₁,
      mul_nonneg hu₁ hw₀, mul_nonneg hu₁ hw₁]
  have hsx : |sMultiplier γ i j v.1| ≤
      2 * C_diagonalSquareRoot 2 * (u₀ + u₁) := by
    simpa [u₀, u₁] using hs j v.1
  have hsy : |sMultiplier γ i j v.2| ≤
      2 * C_diagonalSquareRoot 2 * (w₀ + w₁) := by
    simpa [w₀, w₁] using hs j v.2
  have hprodRaw :
      |sMultiplier γ i j v.1 * sMultiplier γ i j v.2| ≤
        (2 * C_diagonalSquareRoot 2) ^ 2 *
          (u₀ * w₀ + u₀ * w₁ + u₁ * w₀ + u₁ * w₁) := by
    exact aux_abs_mul_le_four_products
      (mul_nonneg (by norm_num) aux_C_diagonalSquareRoot_two_nonneg)
      hu₀ hu₁ hw₀ hw₁ hsx hsy
  have hprod : |sMultiplier γ i j v.1 * sMultiplier γ i j v.2| ≤
      4 * C_diagonalSquareRoot 2 ^ 2 * S := by
    calc
      |sMultiplier γ i j v.1 * sMultiplier γ i j v.2| ≤
          (2 * C_diagonalSquareRoot 2) ^ 2 *
            (u₀ * w₀ + u₀ * w₁ + u₁ * w₀ + u₁ * w₁) := hprodRaw
      _ = 4 * C_diagonalSquareRoot 2 ^ 2 * S := by
        dsimp [S]
        ring
  have hgammaPrev : gammaGaussian γ i (j - 1) v ≤
      C_gaussianBumpDecay 0 2 ^ 2 * r₀ := by
    simpa [gammaGaussian, r₀, aux_hKernelShiftedScale, horientation, W] using
      (aux_twoDimensionalGaussian_le_gaussianBumpProduct
        (fun r => γ.scales i r (j - 1))
        (fun r => (γ.scales_spaced i r (j - 1)).1) (γ.orientation i) v)
  have hgammaCurr : gammaGaussian γ i j v ≤
      C_gaussianBumpDecay 0 2 ^ 2 * r₁ := by
    simpa [gammaGaussian, r₁, aux_hKernelShiftedScale, horientation, W] using
      (aux_twoDimensionalGaussian_le_gaussianBumpProduct
        (fun r => γ.scales i r j)
        (fun r => (γ.scales_spaced i r j).1) (γ.orientation i) v)
  have hgaussConst : 0 ≤ C_gaussianBumpDecay 0 2 := by
    exact aux_C_gaussianBumpDecay_nonneg 0 2
  have hmajorant :
      |sMultiplier γ i j v.1 * sMultiplier γ i j v.2| +
          C_gaussianBumpDecay 0 2 ^ 2 * r₀ +
          C_gaussianBumpDecay 0 2 ^ 2 * r₁ ≤
        (4 * C_diagonalSquareRoot 2 ^ 2 + C_gaussianBumpDecay 0 2 ^ 2) *
          (S + r₀ + r₁) :=
    aux_sixTermKernelMajorant aux_C_diagonalSquareRoot_two_nonneg hgaussConst hS hr₀ hr₁ hprod
  have hsum :
      ((aux_hKernelGaussianMultiset γ i).map fun q =>
        aux_kernelBracketProduct q j v).sum = S + r₀ + r₁ := by
    simp [aux_hKernelGaussianMultiset, horientation, aux_kernelBracketProduct,
      aux_sequencePairOf, W, u₀, u₁, w₀, w₁, S, r₀, r₁]; ring
  calc
    |hMultiplier γ i j v| ≤
        |sMultiplier γ i j v.1 * sMultiplier γ i j v.2| +
          gammaGaussian γ i (j - 1) v + gammaGaussian γ i j v :=
      by simpa only [abs_mul] using (aux_abs_hMultiplier_le γ i j v)
    _ ≤ |sMultiplier γ i j v.1 * sMultiplier γ i j v.2| +
          C_gaussianBumpDecay 0 2 ^ 2 * r₀ +
            C_gaussianBumpDecay 0 2 ^ 2 * r₁ := by
      exact add_le_add (add_le_add le_rfl hgammaPrev) hgammaCurr
    _ ≤ (4 * C_diagonalSquareRoot 2 ^ 2 + C_gaussianBumpDecay 0 2 ^ 2) *
          (S + r₀ + r₁) := hmajorant
    _ = C_hKernelEstimateGaussianDomination *
        ((aux_hKernelGaussianMultiset γ i).map fun q =>
          aux_kernelBracketProduct q j v).sum := by
      rw [hsum]
      unfold C_hKernelEstimateGaussianDomination
      ring
end Auto

-- Prove2me | solution 1 for Auto.aux_hKernelDerivativeGaussianBound_orientation_one_of_sBounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:46.724062+00:00
-- url     : https://prove2.me/submissions/d082d4cb-0d25-482b-8872-9acebec437d1

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_66.hex_b0.Thm_Auto_aux_abs_diagonalDerivative_twoDimensionalGaussian_one_le
public import Theorems.hex_6d.hex_27.Thm_Auto_aux_abs_tensorDerivative_le_four_products
public import Theorems.hex_9d.hex_d1.Thm_Auto_aux_sixTermDerivativeMajorant
public import Theorems.hex_6c.hex_e0.Thm_Auto_aux_tensor_line_differentiable
public import Theorems.hex_91.hex_3e.Thm_Auto_aux_sMultiplier_differentiable
public import Theorems.hex_c5.hex_33.Thm_Auto_aux_gammaGaussian_diagonal_differentiable
public import Theorems.hex_3c.hex_a3.Thm_Auto_aux_abs_hMultiplier_diagonalDerivative_triangle
public import Theorems.hex_53.hex_6f.Thm_Auto_aux_C_diagonalSquareRoot_two_nonneg
public import Theorems.hex_30.hex_eb.Thm_Auto_aux_hKernelShiftedScale_spaced
public import Theorems.hex_54.hex_c3.Thm_Auto_aux_C_derivativeDiagonalSquareRoot_two_nonneg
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
          scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) x))
    (hds : ∀ (j : ℤ) (x : ℝ), |deriv (sMultiplier γ i j) x| ≤
      C_derivativeDiagonalSquareRoot 2 *
        ((aux_hKernelShiftedScale γ i 0 1 j)⁻¹ *
            scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) x +
          (aux_hKernelShiftedScale γ i 1 1 j)⁻¹ *
            scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) x)) :
    aux_HKernelDerivativeGaussianBound γ i (aux_hKernelGaussianMultiset γ i) := by
  classical
  refine ⟨aux_hKernelGaussianMultiset_valid γ i,
    (aux_hKernelGaussianMultiset_card γ i).le, ?_⟩
  intro v j
  let a₀ : ℝ := (aux_hKernelShiftedScale γ i 0 1 j)⁻¹
  let a₁ : ℝ := (aux_hKernelShiftedScale γ i 1 1 j)⁻¹
  let b₀ : ℝ := (aux_hKernelShiftedScale γ i 0 1 j)⁻¹
  let b₁ : ℝ := (aux_hKernelShiftedScale γ i 1 1 j)⁻¹
  let u₀ : ℝ := scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) v.1
  let u₁ : ℝ := scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) v.1
  let w₀ : ℝ := scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) v.2
  let w₁ : ℝ := scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) v.2
  let S : ℝ :=
    (a₀ + b₀) * u₀ * w₀ + (a₀ + b₁) * u₀ * w₁ +
      (a₁ + b₀) * u₁ * w₀ + (a₁ + b₁) * u₁ * w₁
  let r₀ : ℝ :=
    ((aux_hKernelShiftedScale γ i 0 0 j)⁻¹ +
      (aux_hKernelShiftedScale γ i 0 1 j)⁻¹) *
      (scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 0 j) (W 1 v).1 *
        scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) (W 1 v).2)
  let r₁ : ℝ :=
    ((aux_hKernelShiftedScale γ i 1 0 j)⁻¹ +
      (aux_hKernelShiftedScale γ i 1 1 j)⁻¹) *
      (scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 0 j) (W 1 v).1 *
        scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) (W 1 v).2)
  have ha₀ : 0 ≤ a₀ := by
    dsimp [a₀]
    exact inv_nonneg.mpr ((aux_hKernelShiftedScale_spaced γ i 0 1 j).1).le
  have ha₁ : 0 ≤ a₁ := by
    dsimp [a₁]
    exact inv_nonneg.mpr ((aux_hKernelShiftedScale_spaced γ i 1 1 j).1).le
  have hb₀ : 0 ≤ b₀ := by
    dsimp [b₀]
    exact inv_nonneg.mpr ((aux_hKernelShiftedScale_spaced γ i 0 1 j).1).le
  have hb₁ : 0 ≤ b₁ := by
    dsimp [b₁]
    exact inv_nonneg.mpr ((aux_hKernelShiftedScale_spaced γ i 1 1 j).1).le
  have hu₀ : 0 ≤ u₀ := by
    dsimp [u₀]
    exact aux_scaledBracketBump_nonneg 2 ((aux_hKernelShiftedScale_spaced γ i 0 1 j).1) _
  have hu₁ : 0 ≤ u₁ := by
    dsimp [u₁]
    exact aux_scaledBracketBump_nonneg 2 ((aux_hKernelShiftedScale_spaced γ i 1 1 j).1) _
  have hw₀ : 0 ≤ w₀ := by
    dsimp [w₀]
    exact aux_scaledBracketBump_nonneg 2 ((aux_hKernelShiftedScale_spaced γ i 0 1 j).1) _
  have hw₁ : 0 ≤ w₁ := by
    dsimp [w₁]
    exact aux_scaledBracketBump_nonneg 2 ((aux_hKernelShiftedScale_spaced γ i 1 1 j).1) _
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  have hr₀ : 0 ≤ r₀ := by
    dsimp [r₀]
    apply mul_nonneg
    · exact add_nonneg
        (inv_nonneg.mpr ((aux_hKernelShiftedScale_spaced γ i 0 0 j).1).le)
        (inv_nonneg.mpr ((aux_hKernelShiftedScale_spaced γ i 0 1 j).1).le)
    · exact mul_nonneg
        (aux_scaledBracketBump_nonneg 2 ((aux_hKernelShiftedScale_spaced γ i 0 0 j).1) _)
        (aux_scaledBracketBump_nonneg 2 ((aux_hKernelShiftedScale_spaced γ i 0 1 j).1) _)
  have hr₁ : 0 ≤ r₁ := by
    dsimp [r₁]
    apply mul_nonneg
    · exact add_nonneg
        (inv_nonneg.mpr ((aux_hKernelShiftedScale_spaced γ i 1 0 j).1).le)
        (inv_nonneg.mpr ((aux_hKernelShiftedScale_spaced γ i 1 1 j).1).le)
    · exact mul_nonneg
        (aux_scaledBracketBump_nonneg 2 ((aux_hKernelShiftedScale_spaced γ i 1 0 j).1) _)
        (aux_scaledBracketBump_nonneg 2 ((aux_hKernelShiftedScale_spaced γ i 1 1 j).1) _)
  have hsx : |sMultiplier γ i j v.1| ≤ 2 * C_diagonalSquareRoot 2 * (u₀ + u₁) := by
    simpa [u₀, u₁] using hs j v.1
  have hsy : |sMultiplier γ i j v.2| ≤ 2 * C_diagonalSquareRoot 2 * (w₀ + w₁) := by
    simpa [w₀, w₁] using hs j v.2
  have hdsx : |deriv (sMultiplier γ i j) v.1| ≤
      C_derivativeDiagonalSquareRoot 2 * (a₀ * u₀ + a₁ * u₁) := by
    simpa [a₀, a₁, u₀, u₁] using hds j v.1
  have hdsy : |deriv (sMultiplier γ i j) v.2| ≤
      C_derivativeDiagonalSquareRoot 2 * (b₀ * w₀ + b₁ * w₁) := by
    simpa [b₀, b₁, w₀, w₁] using hds j v.2
  have htensor :
      |deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
          sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2| ≤
        4 * C_diagonalSquareRoot 2 * C_derivativeDiagonalSquareRoot 2 * S := by
    simpa [S] using
      (aux_abs_tensorDerivative_le_four_products
        aux_C_diagonalSquareRoot_two_nonneg
        aux_C_derivativeDiagonalSquareRoot_two_nonneg ha₀ ha₁ hb₀ hb₁ hu₀ hu₁ hw₀
          hw₁
        hsx hsy hdsx hdsy)
  have hOne : γ.orientation i = 1 := Fin.eq_one_of_ne_zero _ horientation
  have hgammaPrev :
      |aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v| ≤
        (2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2) * r₀ := by
    calc
      |aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v| ≤
          2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
            ((γ.scales i 0 (j - 1))⁻¹ + (γ.scales i 1 (j - 1))⁻¹) *
              (scaledBracketBump 2 (γ.scales i 0 (j - 1)) (W 1 v).1 *
                scaledBracketBump 2 (γ.scales i 1 (j - 1)) (W 1 v).2) := by
        simpa [gammaGaussian, hOne, W] using
          (aux_abs_diagonalDerivative_twoDimensionalGaussian_one_le
            (fun r => γ.scales i r (j - 1))
            (fun r => (γ.scales_spaced i r (j - 1)).1) v)
      _ = (2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2) * r₀ := by
        simp [r₀, aux_hKernelShiftedScale]
        ring
  have hgammaCurr :
      |aux_diagonalDerivative (gammaGaussian γ i j) v| ≤
        (2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2) * r₁ := by
    calc
      |aux_diagonalDerivative (gammaGaussian γ i j) v| ≤
          2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
            ((γ.scales i 0 j)⁻¹ + (γ.scales i 1 j)⁻¹) *
              (scaledBracketBump 2 (γ.scales i 0 j) (W 1 v).1 *
                scaledBracketBump 2 (γ.scales i 1 j) (W 1 v).2) := by
        simpa [gammaGaussian, hOne, W] using
          (aux_abs_diagonalDerivative_twoDimensionalGaussian_one_le
            (fun r => γ.scales i r j)
            (fun r => (γ.scales_spaced i r j).1) v)
      _ = (2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2) * r₁ := by
        simp [r₁, aux_hKernelShiftedScale]
        ring
  have hsDiff₀ : DifferentiableAt ℝ (sMultiplier γ i j) v.1 :=
    (aux_sMultiplier_differentiable γ i j).differentiableAt
  have hsDiff₁ : DifferentiableAt ℝ (sMultiplier γ i j) v.2 :=
    (aux_sMultiplier_differentiable γ i j).differentiableAt
  have htensorDiff := aux_tensor_line_differentiable hsDiff₀ hsDiff₁
  have htriangle := aux_abs_hMultiplier_diagonalDerivative_triangle γ i j v
    hsDiff₀ hsDiff₁ htensorDiff
    (aux_gammaGaussian_diagonal_differentiable γ i (j - 1) v)
    (aux_gammaGaussian_diagonal_differentiable γ i j v)
  have hmain :
      |aux_diagonalDerivative (hMultiplier γ i j) v| ≤
        |deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
          sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2| +
          (2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2) * r₀ +
          (2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2) * r₁ := by
    linarith [htriangle, hgammaPrev, hgammaCurr]
  have hG : 0 ≤ 2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 := by
    exact mul_nonneg
      (mul_nonneg (by norm_num) (aux_C_gaussianBumpDecay_nonneg 0 2))
      (aux_C_gaussianBumpDecay_nonneg 1 2)
  have hmajorant :
      |deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
          sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2| +
          (2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2) * r₀ +
          (2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2) * r₁ ≤
        (4 * C_diagonalSquareRoot 2 * C_derivativeDiagonalSquareRoot 2 +
          2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2) * (S + r₀ + r₁) := by
    exact aux_sixTermDerivativeMajorant
      aux_C_diagonalSquareRoot_two_nonneg
      aux_C_derivativeDiagonalSquareRoot_two_nonneg hG hS hr₀ hr₁ htensor
  have hsum :
      ((aux_hKernelGaussianMultiset γ i).map fun q =>
        ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) * aux_kernelBracketProduct q j v).sum =
        S + r₀ + r₁ := by
    simp [aux_hKernelGaussianMultiset, horientation, aux_kernelBracketProduct,
      aux_sequencePairOf, W, a₀, a₁, b₀, b₁, u₀, u₁, w₀, w₁, S, r₀, r₁]; ring
  calc
    |aux_diagonalDerivative (hMultiplier γ i j) v| ≤
      (4 * C_diagonalSquareRoot 2 * C_derivativeDiagonalSquareRoot 2 +
        2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2) * (S + r₀ + r₁) :=
      le_trans hmain hmajorant
    _ = C_hKernelDerivativeEstimateGaussianDomination *
        ((aux_hKernelGaussianMultiset γ i).map fun q =>
          ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) * aux_kernelBracketProduct q j v).sum := by
      rw [hsum]
      unfold C_hKernelDerivativeEstimateGaussianDomination
      ring
end Auto

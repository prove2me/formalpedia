-- Prove2me | solution 1 for Auto.aux_abs_diagonalDerivative_twoDimensionalGaussian_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:30.62626+00:00
-- url     : https://prove2.me/submissions/b3ba19dd-70ba-4bd6-9f15-390ef984c4fd

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_1d.hex_ab.Thm_Auto_aux_diagonalDerivative_twoDimensionalGaussian_zero
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg
public import Theorems.hex_84.hex_1b.Thm_Auto_gaussianRescale_deriv_bound
public import Theorems.hex_f1.hex_45.Thm_Auto_gaussianRescale_le_C_gaussianBumpDecay_zero_two


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (t : Fin 2 → ℝ) (ht : ∀ r : Fin 2, 0 < t r) (v : RealPlane) :
    |aux_diagonalDerivative (twoDimensionalGaussian t 0) v| ≤
      2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
        ((t 0)⁻¹ + (t 1)⁻¹) *
          (scaledBracketBump 2 (t 0) v.1 * scaledBracketBump 2 (t 1) v.2) := by
  rw [aux_diagonalDerivative_twoDimensionalGaussian_zero]
  let b₀ : ℝ := scaledBracketBump 2 (t 0) v.1
  let b₁ : ℝ := scaledBracketBump 2 (t 1) v.2
  have hb₀ : 0 ≤ b₀ := by
    dsimp [b₀]
    exact aux_scaledBracketBump_nonneg 2 (ht 0) _
  have hb₁ : 0 ≤ b₁ := by
    dsimp [b₁]
    exact aux_scaledBracketBump_nonneg 2 (ht 1) _
  have hC₀ : 0 ≤ C_gaussianBumpDecay 0 2 := by
    exact aux_C_gaussianBumpDecay_nonneg 0 2
  have hC₁ : 0 ≤ C_gaussianBumpDecay 1 2 := by
    exact aux_C_gaussianBumpDecay_nonneg 1 2
  have hd₀ : |deriv (gaussianRescale (t 0)) v.1| ≤
      (t 0)⁻¹ * C_gaussianBumpDecay 1 2 * b₀ := by
    simpa [b₀] using gaussianRescale_deriv_bound (t := t 0) (x := v.1) (ht 0)
  have hd₁ : |deriv (gaussianRescale (t 1)) v.2| ≤
      (t 1)⁻¹ * C_gaussianBumpDecay 1 2 * b₁ := by
    simpa [b₁] using gaussianRescale_deriv_bound (t := t 1) (x := v.2) (ht 1)
  have hg₀ : |gaussianRescale (t 0) v.1| ≤ C_gaussianBumpDecay 0 2 * b₀ := by
    simpa [b₀] using gaussianRescale_le_C_gaussianBumpDecay_zero_two
      (t := t 0) (x := v.1) (ht 0)
  have hg₁ : |gaussianRescale (t 1) v.2| ≤ C_gaussianBumpDecay 0 2 * b₁ := by
    simpa [b₁] using gaussianRescale_le_C_gaussianBumpDecay_zero_two
      (t := t 1) (x := v.2) (ht 1)
  have hterm₀ :
      |deriv (gaussianRescale (t 0)) v.1 * gaussianRescale (t 1) v.2| ≤
        C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
          (t 0)⁻¹ * (b₀ * b₁) := by
    rw [abs_mul]
    calc
      |deriv (gaussianRescale (t 0)) v.1| * |gaussianRescale (t 1) v.2| ≤
          ((t 0)⁻¹ * C_gaussianBumpDecay 1 2 * b₀) *
            (C_gaussianBumpDecay 0 2 * b₁) :=
        mul_le_mul hd₀ hg₁ (abs_nonneg _)
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr (ht 0).le) hC₁) hb₀)
      _ = C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
          (t 0)⁻¹ * (b₀ * b₁) := by ring
  have hterm₁ :
      |gaussianRescale (t 0) v.1 * deriv (gaussianRescale (t 1)) v.2| ≤
        C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
          (t 1)⁻¹ * (b₀ * b₁) := by
    rw [abs_mul]
    calc
      |gaussianRescale (t 0) v.1| * |deriv (gaussianRescale (t 1)) v.2| ≤
          (C_gaussianBumpDecay 0 2 * b₀) *
            ((t 1)⁻¹ * C_gaussianBumpDecay 1 2 * b₁) :=
        mul_le_mul hg₀ hd₁ (abs_nonneg _)
          (mul_nonneg hC₀ hb₀)
      _ = C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
          (t 1)⁻¹ * (b₀ * b₁) := by ring
  have hcore :
      C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
          (t 0)⁻¹ * (b₀ * b₁) +
        C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
          (t 1)⁻¹ * (b₀ * b₁) =
        C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
          ((t 0)⁻¹ + (t 1)⁻¹) * (b₀ * b₁) := by ring
  have hnonneg : 0 ≤ C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
      ((t 0)⁻¹ + (t 1)⁻¹) * (b₀ * b₁) := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hC₀ hC₁)
        (add_nonneg (inv_nonneg.mpr (ht 0).le) (inv_nonneg.mpr (ht 1).le)))
      (mul_nonneg hb₀ hb₁)
  calc
    |deriv (gaussianRescale (t 0)) v.1 * gaussianRescale (t 1) v.2 +
        gaussianRescale (t 0) v.1 * deriv (gaussianRescale (t 1)) v.2| ≤
        |deriv (gaussianRescale (t 0)) v.1 * gaussianRescale (t 1) v.2| +
          |gaussianRescale (t 0) v.1 * deriv (gaussianRescale (t 1)) v.2| :=
      abs_add_le _ _
    _ ≤ C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
          (t 0)⁻¹ * (b₀ * b₁) +
        C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
          (t 1)⁻¹ * (b₀ * b₁) := add_le_add hterm₀ hterm₁
    _ = C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
          ((t 0)⁻¹ + (t 1)⁻¹) * (b₀ * b₁) := hcore
    _ ≤ 2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
          ((t 0)⁻¹ + (t 1)⁻¹) * (b₀ * b₁) := by nlinarith
    _ = 2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
        ((t 0)⁻¹ + (t 1)⁻¹) *
          (scaledBracketBump 2 (t 0) v.1 * scaledBracketBump 2 (t 1) v.2) := by
      simp only [b₀, b₁]
end Auto

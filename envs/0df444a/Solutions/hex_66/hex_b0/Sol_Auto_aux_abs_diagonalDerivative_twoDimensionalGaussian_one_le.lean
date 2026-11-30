-- Prove2me | solution 1 for Auto.aux_abs_diagonalDerivative_twoDimensionalGaussian_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:59.638396+00:00
-- url     : https://prove2.me/submissions/0d06d1f2-97df-441a-88ec-7f88cc4cc216

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_74.hex_1e.Thm_Auto_aux_diagonalDerivative_twoDimensionalGaussian_one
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
    |aux_diagonalDerivative (twoDimensionalGaussian t 1) v| ≤
      2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
        ((t 0)⁻¹ + (t 1)⁻¹) *
          (scaledBracketBump 2 (t 0) (W 1 v).1 *
            scaledBracketBump 2 (t 1) (W 1 v).2) := by
  rw [aux_diagonalDerivative_twoDimensionalGaussian_one]
  let b₀ : ℝ := scaledBracketBump 2 (t 0) (W 1 v).1
  let b₁ : ℝ := scaledBracketBump 2 (t 1) (W 1 v).2
  have hb₀ : 0 ≤ b₀ := by
    dsimp [b₀]
    exact aux_scaledBracketBump_nonneg 2 (ht 0) _
  have hb₁ : 0 ≤ b₁ := by
    dsimp [b₁]
    exact aux_scaledBracketBump_nonneg 2 (ht 1) _
  have hC₀ : 0 ≤ C_gaussianBumpDecay 0 2 :=
    aux_C_gaussianBumpDecay_nonneg 0 2
  have hC₁ : 0 ≤ C_gaussianBumpDecay 1 2 :=
    aux_C_gaussianBumpDecay_nonneg 1 2
  have hinv₀ : 0 ≤ (t 0)⁻¹ := inv_nonneg.mpr (ht 0).le
  have hinv₁ : 0 ≤ (t 1)⁻¹ := inv_nonneg.mpr (ht 1).le
  have hd₀ : |deriv (gaussianRescale (t 0)) (W 1 v).1| ≤
      (t 0)⁻¹ * C_gaussianBumpDecay 1 2 * b₀ := by
    simpa [b₀] using gaussianRescale_deriv_bound
      (t := t 0) (x := (W 1 v).1) (ht 0)
  have hg₁ : |gaussianRescale (t 1) (W 1 v).2| ≤
      C_gaussianBumpDecay 0 2 * b₁ := by
    simpa [b₁] using gaussianRescale_le_C_gaussianBumpDecay_zero_two
      (t := t 1) (x := (W 1 v).2) (ht 1)
  have hsqrtNonneg : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsqrtLe : Real.sqrt (2 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hrightNonneg : 0 ≤ (t 0)⁻¹ * C_gaussianBumpDecay 1 2 * b₀ :=
    mul_nonneg (mul_nonneg hinv₀ hC₁) hb₀
  have hrest : 0 ≤ C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * b₀ * b₁ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₀ hC₁) hb₀) hb₁
  have hfactor : Real.sqrt (2 : ℝ) * (t 0)⁻¹ ≤
      2 * ((t 0)⁻¹ + (t 1)⁻¹) := by
    calc
      Real.sqrt (2 : ℝ) * (t 0)⁻¹ ≤ 2 * (t 0)⁻¹ :=
        mul_le_mul_of_nonneg_right hsqrtLe hinv₀
      _ ≤ 2 * ((t 0)⁻¹ + (t 1)⁻¹) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hinv₁) (by norm_num)
  calc
    |Real.sqrt 2 * deriv (gaussianRescale (t 0)) (W 1 v).1 *
        gaussianRescale (t 1) (W 1 v).2| =
        Real.sqrt 2 * (|deriv (gaussianRescale (t 0)) (W 1 v).1| *
          |gaussianRescale (t 1) (W 1 v).2|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hsqrtNonneg]
      ring
    _ ≤ Real.sqrt 2 *
        (((t 0)⁻¹ * C_gaussianBumpDecay 1 2 * b₀) *
          (C_gaussianBumpDecay 0 2 * b₁)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hd₀ hg₁ (abs_nonneg _) hrightNonneg) hsqrtNonneg
    _ = (Real.sqrt 2 * (t 0)⁻¹) *
        (C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * b₀ * b₁) := by
      ring
    _ ≤ (2 * ((t 0)⁻¹ + (t 1)⁻¹)) *
        (C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * b₀ * b₁) :=
      mul_le_mul_of_nonneg_right hfactor hrest
    _ = 2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
        ((t 0)⁻¹ + (t 1)⁻¹) * (b₀ * b₁) := by ring
    _ = 2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
        ((t 0)⁻¹ + (t 1)⁻¹) *
          (scaledBracketBump 2 (t 0) (W 1 v).1 *
            scaledBracketBump 2 (t 1) (W 1 v).2) := by
      simp only [b₀, b₁]
end Auto

-- Prove2me | solution 1 for Auto.diagonalSquareRoot_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:26.151189+00:00
-- url     : https://prove2.me/submissions/172eec32-6c27-4ee4-bf2c-c7d89448d0c7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_22.hex_40.Thm_Auto_aux_twoBumpEstimate_two_two
public import Theorems.hex_57.hex_09.Thm_Auto_aux_diagonalSquareRoot_representation
public import Theorems.hex_85.hex_d1.Thm_Auto_aux_diagonalSquareRoot_gaussianRescale_bound
public import Theorems.hex_c9.hex_f3.Thm_Auto_aux_diagonalSquareRoot_convolution_bound
public import Theorems.hex_61.hex_60.Thm_Auto_aux_diagonalScaleGeometry
public import Theorems.hex_5c.hex_9e.Thm_Auto_aux_diagonalScaleComparisons

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (_hN : 1 ≤ N) {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) (x : ℝ) :
    |diagonalSquareRoot t₀ t₁ x| ≤ C_diagonalSquareRoot N *
      (scaledBracketBump N t₀ x + scaledBracketBump 2 t₁ x) := by
  let σ : ℝ := t₀ * (Real.sqrt 2)⁻¹
  let r : ℝ := Real.sqrt (t₁ ^ 2 - t₀ ^ 2)
  obtain ⟨hσ, hσr, _hrle, _ht₀σ, _ht₁r⟩ := aux_diagonalScaleGeometry ht hscale
  have hr : 0 < r := by
    dsimp [r]
    apply Real.sqrt_pos.2
    calc
      t₁ ^ 2 - t₀ ^ 2 = (t₁ - t₀) * (t₁ + t₀) := by ring
      _ > 0 := mul_pos (by linarith) (by linarith)
  have hgauss := aux_diagonalSquareRoot_gaussianRescale_bound σ x hσ N
  have hconv := aux_diagonalSquareRoot_convolution_bound σ r x hσ hr hσr
  have hrepresentation := aux_diagonalSquareRoot_representation ht hscale x
  have hmain : |diagonalSquareRoot t₀ t₁ x| ≤
      C_gaussianBumpDecay 0 N * scaledBracketBump N σ x +
        (C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2) *
          scaledBracketBump 2 r x := by
    rw [hrepresentation]
    refine (show |gaussianRescale σ x -
      ∫ y : ℝ, gaussianRescale σ (x - y) * aux_diagonalSquareRoot_rhoScale r y| ≤
        |gaussianRescale σ x| +
          |∫ y : ℝ, gaussianRescale σ (x - y) * aux_diagonalSquareRoot_rhoScale r y| by
      simpa using (abs_sub_le (gaussianRescale σ x) 0
        (∫ y : ℝ, gaussianRescale σ (x - y) * aux_diagonalSquareRoot_rhoScale r y))).trans ?_
    exact add_le_add hgauss hconv
  obtain ⟨hσscale, hrscale⟩ := aux_diagonalScaleComparisons N ht hscale
  have hA : 0 ≤ C_gaussianBumpDecay 0 N := by
    unfold C_gaussianBumpDecay
    apply mul_nonneg <;> exact Real.rpow_nonneg (by positivity) _
  have hB : 0 ≤ C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay *
      C_twoBumpEstimate 2 2 := by
    have hgauss : 0 ≤ C_gaussianBumpDecay 0 2 := by
      unfold C_gaussianBumpDecay
      apply mul_nonneg <;> exact Real.rpow_nonneg (by positivity) _
    have hsqrt : 0 ≤ C_squareRootGaussianDecay := by
      norm_num [C_squareRootGaussianDecay]
    have htwo : 0 ≤ C_twoBumpEstimate 2 2 := by
      rw [aux_twoBumpEstimate_two_two]
      norm_num
    exact mul_nonneg (mul_nonneg hgauss hsqrt) htwo
  have hσb : 0 ≤ scaledBracketBump N σ x := by
    unfold scaledBracketBump
    positivity
  have hrb : 0 ≤ scaledBracketBump 2 r x := by
    unfold scaledBracketBump
    positivity
  calc
    |diagonalSquareRoot t₀ t₁ x| ≤
        C_gaussianBumpDecay 0 N * scaledBracketBump N σ x +
          (C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2) *
            scaledBracketBump 2 r x := hmain
    _ ≤ max (C_gaussianBumpDecay 0 N)
          (C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2) *
          scaledBracketBump N σ x +
        max (C_gaussianBumpDecay 0 N)
          (C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2) *
          scaledBracketBump 2 r x := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hσb
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hrb
    _ = max (C_gaussianBumpDecay 0 N)
          (C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2) *
        (scaledBracketBump N σ x + scaledBracketBump 2 r x) := by ring
    _ ≤ max (C_gaussianBumpDecay 0 N)
          (C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2) *
        (Real.sqrt 2 * scaledBracketBump N t₀ x +
          Real.sqrt 2 * scaledBracketBump 2 t₁ x) := by
      apply mul_le_mul_of_nonneg_left
      · exact add_le_add hσscale hrscale
      · exact le_trans hA (le_max_left _ _)
    _ = C_diagonalSquareRoot N *
        (scaledBracketBump N t₀ x + scaledBracketBump 2 t₁ x) := by
      rw [C_diagonalSquareRoot]
      ring
end Auto

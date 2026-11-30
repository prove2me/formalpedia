-- Prove2me | solution 1 for Auto.aux_diagonalScaleComparisons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:44.627905+00:00
-- url     : https://prove2.me/submissions/abd6bf94-4366-4fbe-98ec-14f87160a1aa

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_17.hex_d7.Thm_Auto_aux_scaledBracketBump_scale_le
public import Theorems.hex_61.hex_60.Thm_Auto_aux_diagonalScaleGeometry

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) {t₀ t₁ x : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) :
    scaledBracketBump N (t₀ * (Real.sqrt 2)⁻¹) x ≤
      Real.sqrt 2 * scaledBracketBump N t₀ x ∧
    scaledBracketBump 2 (Real.sqrt (t₁ ^ 2 - t₀ ^ 2)) x ≤
      Real.sqrt 2 * scaledBracketBump 2 t₁ x := by
  obtain ⟨hσ, _hσr, hrt, ht₀σ, ht₁r⟩ := aux_diagonalScaleGeometry ht hscale
  have ht₀ : 0 < t₀ := by linarith
  have ht₁ : 0 < t₁ := by linarith
  have hroot₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hroot₂_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hroot₂_one : 1 ≤ Real.sqrt 2 := by
    nlinarith [hroot₂_sq, Real.sqrt_nonneg (2 : ℝ)]
  have hσt₀ : t₀ * (Real.sqrt 2)⁻¹ ≤ t₀ := by
    have hinv : (Real.sqrt 2)⁻¹ ≤ 1 := (inv_le_one₀ hroot₂).2 hroot₂_one
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv ht₀.le
  constructor
  · exact aux_scaledBracketBump_scale_le N hσ ht₀ hσt₀ hroot₂.le ht₀σ
  · exact aux_scaledBracketBump_scale_le 2
      (Real.sqrt_pos.2 (by
        calc
          t₁ ^ 2 - t₀ ^ 2 = (t₁ - t₀) * (t₁ + t₀) := by ring
          _ > 0 := mul_pos (by linarith) (by positivity)))
      ht₁ hrt hroot₂.le ht₁r
end Auto

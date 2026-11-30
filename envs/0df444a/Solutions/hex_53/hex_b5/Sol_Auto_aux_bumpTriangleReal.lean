-- Prove2me | solution 1 for Auto.aux_bumpTriangleReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:32:49.050434+00:00
-- url     : https://prove2.me/submissions/4a74007a-0ee6-4f02-8c82-3087271f6226

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_17.hex_7c.Thm_Auto_aux_scaledBracketBumpReal_le_of_abs_le_mul

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {c₀ c₁ u v w s₀ s₁ n₀ n₁ : ℝ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hw : w = c₀ * u + c₁ * v) :
    scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ v ≤
      C_bumpTriangle c₀ c₁ n₀ n₁ *
        (scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ w +
          scaledBracketBumpReal n₀ s₀ w * scaledBracketBumpReal n₁ s₁ v) := by
  let T : ℝ := C_bumpTriangleTilde c₀ c₁
  have hA₀pos : 0 < 2 * |c₀| := mul_pos (by norm_num) (abs_pos.mpr hc₀)
  have hA₁pos : 0 < 2 * |c₁| := mul_pos (by norm_num) (abs_pos.mpr hc₁)
  have hT₀ : 2 * |c₀| ≤ T := by
    dsimp [T, C_bumpTriangleTilde]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hT₀inv : (2 * |c₀|)⁻¹ ≤ T := by
    dsimp [T, C_bumpTriangleTilde]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hT₁ : 2 * |c₁| ≤ T := by
    dsimp [T, C_bumpTriangleTilde]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hT₁inv : (2 * |c₁|)⁻¹ ≤ T := by
    dsimp [T, C_bumpTriangleTilde]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hTnonneg : 0 ≤ T := hA₀pos.le.trans hT₀
  have hCnonneg : 0 ≤ C_bumpTriangle c₀ c₁ n₀ n₁ := by
    unfold C_bumpTriangle
    exact (Real.rpow_nonneg hTnonneg n₀).trans (le_max_left _ _)
  have hnon₀ (z : ℝ) : 0 ≤ scaledBracketBumpReal n₀ s₀ z :=
    aux_scaledBracketBumpReal_nonneg n₀ s₀ z hs₀
  have hnon₁ (z : ℝ) : 0 ≤ scaledBracketBumpReal n₁ s₁ z :=
    aux_scaledBracketBumpReal_nonneg n₁ s₁ z hs₁
  by_cases hbranch : 2 * |c₀| * |u| ≥ 2 * |c₁| * |v|
  · have hrel : |w| ≤ (2 * |c₀|) * |u| := by
      rw [hw]
      calc
        |c₀ * u + c₁ * v| ≤ |c₀ * u| + |c₁ * v| := abs_add_le _ _
        _ = |c₀| * |u| + |c₁| * |v| := by rw [abs_mul, abs_mul]
        _ ≤ 2 * |c₀| * |u| := by nlinarith
    have hcomp : scaledBracketBumpReal n₀ s₀ u ≤
        Real.rpow T n₀ * scaledBracketBumpReal n₀ s₀ w := by
      exact aux_scaledBracketBumpReal_le_of_abs_le_mul n₀ hn₀ hs₀ hA₀pos
        hT₀ hT₀inv hrel
    have hprod : scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ v ≤
        Real.rpow T n₀ *
          (scaledBracketBumpReal n₀ s₀ w * scaledBracketBumpReal n₁ s₁ v) := by
      calc
        scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ v ≤
            (Real.rpow T n₀ * scaledBracketBumpReal n₀ s₀ w) *
              scaledBracketBumpReal n₁ s₁ v :=
          mul_le_mul_of_nonneg_right hcomp (hnon₁ _)
        _ = Real.rpow T n₀ *
            (scaledBracketBumpReal n₀ s₀ w * scaledBracketBumpReal n₁ s₁ v) := by ring
    calc
      scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ v ≤
          Real.rpow T n₀ *
            (scaledBracketBumpReal n₀ s₀ w * scaledBracketBumpReal n₁ s₁ v) := hprod
      _ ≤ C_bumpTriangle c₀ c₁ n₀ n₁ *
          (scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ w +
            scaledBracketBumpReal n₀ s₀ w * scaledBracketBumpReal n₁ s₁ v) := by
        change Real.rpow T n₀ *
            (scaledBracketBumpReal n₀ s₀ w * scaledBracketBumpReal n₁ s₁ v) ≤
          max (Real.rpow T n₀) (Real.rpow T n₁) *
            (scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ w +
              scaledBracketBumpReal n₀ s₀ w * scaledBracketBumpReal n₁ s₁ v)
        apply mul_le_mul
        · exact le_max_left _ _
        · exact le_add_of_nonneg_left (mul_nonneg (hnon₀ _) (hnon₁ _))
        · exact mul_nonneg (hnon₀ _) (hnon₁ _)
        · exact (Real.rpow_nonneg hTnonneg _).trans (le_max_left _ _)
  · have hbranch' : 2 * |c₀| * |u| ≤ 2 * |c₁| * |v| := le_of_not_ge hbranch
    have hrel : |w| ≤ (2 * |c₁|) * |v| := by
      rw [hw]
      calc
        |c₀ * u + c₁ * v| ≤ |c₀ * u| + |c₁ * v| := abs_add_le _ _
        _ = |c₀| * |u| + |c₁| * |v| := by rw [abs_mul, abs_mul]
        _ ≤ 2 * |c₁| * |v| := by nlinarith
    have hcomp : scaledBracketBumpReal n₁ s₁ v ≤
        Real.rpow T n₁ * scaledBracketBumpReal n₁ s₁ w := by
      exact aux_scaledBracketBumpReal_le_of_abs_le_mul n₁ hn₁ hs₁ hA₁pos
        hT₁ hT₁inv hrel
    have hprod : scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ v ≤
        Real.rpow T n₁ *
          (scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ w) := by
      calc
        scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ v ≤
            scaledBracketBumpReal n₀ s₀ u *
              (Real.rpow T n₁ * scaledBracketBumpReal n₁ s₁ w) :=
          mul_le_mul_of_nonneg_left hcomp (hnon₀ _)
        _ = Real.rpow T n₁ *
            (scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ w) := by ring
    calc
      scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ v ≤
          Real.rpow T n₁ *
            (scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ w) := hprod
      _ ≤ C_bumpTriangle c₀ c₁ n₀ n₁ *
          (scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ w +
            scaledBracketBumpReal n₀ s₀ w * scaledBracketBumpReal n₁ s₁ v) := by
        change Real.rpow T n₁ *
            (scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ w) ≤
          max (Real.rpow T n₀) (Real.rpow T n₁) *
            (scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ w +
              scaledBracketBumpReal n₀ s₀ w * scaledBracketBumpReal n₁ s₁ v)
        apply mul_le_mul
        · exact le_max_right _ _
        · exact le_add_of_nonneg_right (mul_nonneg (hnon₀ _) (hnon₁ _))
        · exact mul_nonneg (hnon₀ _) (hnon₁ _)
        · exact (Real.rpow_nonneg hTnonneg _).trans (le_max_right _ _)
end Auto

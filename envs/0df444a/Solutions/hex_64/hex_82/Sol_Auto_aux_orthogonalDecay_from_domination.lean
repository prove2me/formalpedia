-- Prove2me | solution 1 for Auto.aux_orthogonalDecay_from_domination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:24:29.711635+00:00
-- url     : https://prove2.me/submissions/7389ece0-f757-45f9-ab21-641e5fa590a8

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_cc.hex_ad.Thm_Auto_compare_brackets
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {A n₀ n₁ s₀ s₁ u₀ u₁ p₀ p₁ : ℝ}
    (hA : 0 < A) (hAone : 1 ≤ A) (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hdom : |p₀| ≤ A * |u₁| ∨ |p₁| ≤ A * |u₀|) :
    scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ u₁ ≤
      max (Real.rpow A n₀) (Real.rpow A n₁) *
        (scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ p₀ +
          scaledBracketBumpReal n₀ s₀ p₁ * scaledBracketBumpReal n₁ s₁ u₁) := by
  have hnon₀ (z : ℝ) : 0 ≤ scaledBracketBumpReal n₀ s₀ z :=
    aux_scaledBracketBumpReal_nonneg n₀ s₀ z hs₀
  have hnon₁ (z : ℝ) : 0 ≤ scaledBracketBumpReal n₁ s₁ z :=
    aux_scaledBracketBumpReal_nonneg n₁ s₁ z hs₁
  rcases hdom with hdom | hdom
  · have hcomp := compare_brackets n₁ hn₁ hs₁ (by norm_num : (0 : ℝ) < 1) hAone hAone
      (by simpa using hdom)
    have hcomp' : Real.rpow A (-n₁) * scaledBracketBumpReal n₁ s₁ u₁ ≤
        scaledBracketBumpReal n₁ s₁ p₀ := by
      simpa using hcomp
    have hB : scaledBracketBumpReal n₁ s₁ u₁ ≤
        Real.rpow A n₁ * scaledBracketBumpReal n₁ s₁ p₀ := by
      calc
        scaledBracketBumpReal n₁ s₁ u₁ = Real.rpow A n₁ *
            (Real.rpow A (-n₁) * scaledBracketBumpReal n₁ s₁ u₁) := by
          change scaledBracketBumpReal n₁ s₁ u₁ = A ^ n₁ *
            (A ^ (-n₁) * scaledBracketBumpReal n₁ s₁ u₁)
          rw [← mul_assoc, ← Real.rpow_add hA]
          norm_num
        _ ≤ Real.rpow A n₁ * scaledBracketBumpReal n₁ s₁ p₀ :=
          mul_le_mul_of_nonneg_left hcomp' (Real.rpow_nonneg hA.le _)
    have hprod : scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ u₁ ≤
        Real.rpow A n₁ *
          (scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ p₀) := by
      calc
        scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ u₁ ≤
            scaledBracketBumpReal n₀ s₀ u₀ *
              (Real.rpow A n₁ * scaledBracketBumpReal n₁ s₁ p₀) :=
          mul_le_mul_of_nonneg_left hB (hnon₀ _)
        _ = Real.rpow A n₁ * (scaledBracketBumpReal n₀ s₀ u₀ *
            scaledBracketBumpReal n₁ s₁ p₀) := by ring
    calc
      scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ u₁ ≤
          Real.rpow A n₁ *
            (scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ p₀) := hprod
      _ ≤ max (Real.rpow A n₀) (Real.rpow A n₁) *
          (scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ p₀ +
            scaledBracketBumpReal n₀ s₀ p₁ * scaledBracketBumpReal n₁ s₁ u₁) := by
        apply mul_le_mul
        · exact le_max_right _ _
        · exact le_add_of_nonneg_right (mul_nonneg (hnon₀ _) (hnon₁ _))
        · exact mul_nonneg (hnon₀ _) (hnon₁ _)
        · exact (Real.rpow_nonneg hA.le _).trans (le_max_right _ _)
  · have hcomp := compare_brackets n₀ hn₀ hs₀ (by norm_num : (0 : ℝ) < 1) hAone hAone
      (by simpa using hdom)
    have hcomp' : Real.rpow A (-n₀) * scaledBracketBumpReal n₀ s₀ u₀ ≤
        scaledBracketBumpReal n₀ s₀ p₁ := by
      simpa using hcomp
    have hB : scaledBracketBumpReal n₀ s₀ u₀ ≤
        Real.rpow A n₀ * scaledBracketBumpReal n₀ s₀ p₁ := by
      calc
        scaledBracketBumpReal n₀ s₀ u₀ = Real.rpow A n₀ *
            (Real.rpow A (-n₀) * scaledBracketBumpReal n₀ s₀ u₀) := by
          change scaledBracketBumpReal n₀ s₀ u₀ = A ^ n₀ *
            (A ^ (-n₀) * scaledBracketBumpReal n₀ s₀ u₀)
          rw [← mul_assoc, ← Real.rpow_add hA]
          norm_num
        _ ≤ Real.rpow A n₀ * scaledBracketBumpReal n₀ s₀ p₁ :=
          mul_le_mul_of_nonneg_left hcomp' (Real.rpow_nonneg hA.le _)
    have hprod : scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ u₁ ≤
        Real.rpow A n₀ *
          (scaledBracketBumpReal n₀ s₀ p₁ * scaledBracketBumpReal n₁ s₁ u₁) := by
      calc
        scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ u₁ ≤
            (Real.rpow A n₀ * scaledBracketBumpReal n₀ s₀ p₁) *
              scaledBracketBumpReal n₁ s₁ u₁ :=
          mul_le_mul_of_nonneg_right hB (hnon₁ _)
        _ = Real.rpow A n₀ * (scaledBracketBumpReal n₀ s₀ p₁ *
            scaledBracketBumpReal n₁ s₁ u₁) := by ring
    calc
      scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ u₁ ≤
          Real.rpow A n₀ *
            (scaledBracketBumpReal n₀ s₀ p₁ * scaledBracketBumpReal n₁ s₁ u₁) := hprod
      _ ≤ max (Real.rpow A n₀) (Real.rpow A n₁) *
          (scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ p₀ +
            scaledBracketBumpReal n₀ s₀ p₁ * scaledBracketBumpReal n₁ s₁ u₁) := by
        apply mul_le_mul
        · exact le_max_left _ _
        · exact le_add_of_nonneg_left (mul_nonneg (hnon₀ _) (hnon₁ _))
        · exact mul_nonneg (hnon₀ _) (hnon₁ _)
        · exact (Real.rpow_nonneg hA.le _).trans (le_max_left _ _)
end Auto

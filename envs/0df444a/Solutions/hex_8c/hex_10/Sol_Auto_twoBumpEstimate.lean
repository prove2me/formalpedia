-- Prove2me | solution 1 for Auto.twoBumpEstimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:18:09.568131+00:00
-- url     : https://prove2.me/submissions/b5f2d196-261d-405d-a7dc-58b11862cbac

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_04.hex_65.Thm_Auto_aux_integral_scaledBracketBumpReal_eq
public import Theorems.hex_36.hex_b4.Thm_Auto_aux_integrable_scaledBracketBumpReal_translate
public import Theorems.hex_61.hex_d3.Thm_Auto_aux_twoBump_pointwise_sameExponent
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_f0.hex_16.Thm_Auto_aux_twoBump_integral_pointwise
public import Theorems.hex_f8.hex_b8.Thm_Auto_aux_twoBump_constant_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x₀ x₁ s₀ s₁ n₀ n₁ : ℝ)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₀)
    (hn₀ : 1 < n₀) (hn₁ : 1 < n₁) :
    |∫ p : ℝ, scaledBracketBumpReal n₀ s₀ (x₀ - p) *
      scaledBracketBumpReal n₁ s₁ (x₁ - p)| ≤
      C_twoBumpEstimate n₀ n₁ *
        scaledBracketBumpReal (min n₀ n₁) s₀ (x₀ - x₁) := by
  let n : ℝ := min n₀ n₁
  have hn : 1 < n := lt_min hn₀ hn₁
  have hn₀' : n ≤ n₀ := min_le_left _ _
  have hn₁' : n ≤ n₁ := min_le_right _ _
  let f : ℝ → ℝ := fun p =>
    scaledBracketBumpReal n₀ s₀ (x₀ - p) * scaledBracketBumpReal n₁ s₁ (x₁ - p)
  let g : ℝ → ℝ := fun p => scaledBracketBumpReal n s₀ (x₀ - p)
  let h : ℝ → ℝ := fun p => scaledBracketBumpReal n s₁ (x₁ - p)
  let K : ℝ := 2 ^ (n - 1)
  let w : ℝ := scaledBracketBumpReal n s₀ (x₀ - x₁)
  have hg : Integrable g := aux_integrable_scaledBracketBumpReal_translate n s₀ x₀ hn hs₀
  have hh : Integrable h := aux_integrable_scaledBracketBumpReal_translate n s₁ x₁ hn hs₁
  have hfn (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hs₀)
      (aux_scaledBracketBumpReal_nonneg _ _ _ hs₁)
  have hpoint (p : ℝ) : f p ≤ K * w * (g p + h p) := by
    have hred₀ := aux_scaledBracketBumpReal_exponent_reduce n n₀ s₀ (x₀ - p) hs₀ hn₀'
    have hred₁ := aux_scaledBracketBumpReal_exponent_reduce n n₁ s₁ (x₁ - p) hs₁ hn₁'
    have hlower : f p ≤
        scaledBracketBumpReal n s₀ (x₀ - p) * scaledBracketBumpReal n s₁ (x₁ - p) := by
      dsimp [f]
      calc
        scaledBracketBumpReal n₀ s₀ (x₀ - p) * scaledBracketBumpReal n₁ s₁ (x₁ - p) ≤
            scaledBracketBumpReal n s₀ (x₀ - p) * scaledBracketBumpReal n₁ s₁ (x₁ - p) :=
          mul_le_mul_of_nonneg_right hred₀ (aux_scaledBracketBumpReal_nonneg _ _ _ hs₁)
        _ ≤ scaledBracketBumpReal n s₀ (x₀ - p) * scaledBracketBumpReal n s₁ (x₁ - p) :=
          mul_le_mul_of_nonneg_left hred₁ (aux_scaledBracketBumpReal_nonneg _ _ _ hs₀)
    have hsame := aux_twoBump_pointwise_sameExponent n s₀ s₁ (x₀ - p) (p - x₁) hn hs₀ hs₁ hs
    have hsign : scaledBracketBumpReal n s₁ (x₁ - p) =
        scaledBracketBumpReal n s₁ (p - x₁) := by
      rw [show x₁ - p = -(p - x₁) by ring, aux_scaledBracketBumpReal_neg]
    have hsum : (x₀ - p) + (p - x₁) = x₀ - x₁ := by ring
    dsimp [K, w, g, h]
    rw [hsign] at hlower
    rw [hsum] at hsame
    have hcombined := hlower.trans hsame
    rw [← hsign] at hcombined
    exact hcombined
  have hint := aux_twoBump_integral_pointwise hg hh hfn hpoint
  have hgval : ∫ p : ℝ, g p = 2 / (n - 1) :=
    aux_integral_scaledBracketBumpReal_eq n s₀ x₀ hn hs₀
  have hhval : ∫ p : ℝ, h p = 2 / (n - 1) :=
    aux_integral_scaledBracketBumpReal_eq n s₁ x₁ hn hs₁
  have hC : K * (4 / (n - 1)) ≤ C_twoBumpEstimate n₀ n₁ := by
    dsimp [K, n]
    simpa [C_twoBumpEstimate] using aux_twoBump_constant_bound n hn
  have hw : 0 ≤ w := aux_scaledBracketBumpReal_nonneg _ _ _ hs₀
  have hfinal : ∫ p : ℝ, f p ≤ C_twoBumpEstimate n₀ n₁ * w := by
    calc
      ∫ p : ℝ, f p ≤ K * w * ((∫ p : ℝ, g p) + ∫ p : ℝ, h p) := hint
      _ = (K * (4 / (n - 1))) * w := by rw [hgval, hhval]; ring
      _ ≤ C_twoBumpEstimate n₀ n₁ * w := mul_le_mul_of_nonneg_right hC hw
  change |∫ p : ℝ, f p| ≤ C_twoBumpEstimate n₀ n₁ * w
  rw [abs_of_nonneg (integral_nonneg hfn)]
  exact hfinal
end Auto

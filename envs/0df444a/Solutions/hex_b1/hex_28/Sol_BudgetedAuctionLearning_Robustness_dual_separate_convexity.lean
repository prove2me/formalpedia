-- Prove2me | solution 1 for BudgetedAuctionLearning.Robustness.dual_separate_convexity
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:48:32.313166+00:00
-- url     : https://prove2.me/submissions/b944fbbc-9adb-4d7f-b6b4-3c9cc72f4e79

import Mathlib
import Definitions.hex_8f.hex_33.Def_BudgetedAuctionLearning_Robustness_DualPotential

section
open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal ENNReal

namespace BudgetedAuctionLearning.Robustness
namespace Dev.Convex

lemma term_conv (e : ℝ≥0∞) (he : e ≠ ⊤) (P₁ P₂ P : ℝ≥0∞) (c₁ c₂ c t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hP : P = ENNReal.ofReal t * P₁ + ENNReal.ofReal (1 - t) * P₂) (hc : c = t * c₁ + (1 - t) * c₂) :
    ((e : ℝ≥0∞) : EReal) - ((P : ℝ≥0∞) : EReal) + (c : EReal) ≤
      (t : EReal) * (((e : ℝ≥0∞) : EReal) - ((P₁ : ℝ≥0∞) : EReal) + (c₁ : EReal)) +
        ((1 - t : ℝ) : EReal) * (((e : ℝ≥0∞) : EReal) - ((P₂ : ℝ≥0∞) : EReal) + (c₂ : EReal)) := by
  obtain ⟨e', rfl⟩ : ∃ e' : ℝ≥0, e = e' := ⟨e.toNNReal, (ENNReal.coe_toNNReal he).symm⟩
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · subst h0
    simp at hP hc ⊢
    subst hP; subst hc; simp
  rcases eq_or_lt_of_le ht1 with h1 | h1
  · subst h1
    simp at hP hc ⊢
    subst hP; subst hc; simp
  have h1' : 0 < 1 - t := by linarith
  by_cases hP1 : P₁ = ⊤
  · have : P = ⊤ := by
      rw [hP, hP1, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h0).ne']; simp
    subst this
    simp
  by_cases hP2 : P₂ = ⊤
  · have : P = ⊤ := by
      rw [hP, hP2, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1').ne']; simp
    subst this
    simp
  have hPf : P ≠ ⊤ := by
    rw [hP]; simp [ENNReal.mul_eq_top, hP1, hP2]
  have hPr : P.toReal = t * P₁.toReal + (1 - t) * P₂.toReal := by
    rw [hP, ENNReal.toReal_add (by simp [ENNReal.mul_eq_top, hP1]) (by simp [ENNReal.mul_eq_top, hP2]),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0,
      ENNReal.toReal_ofReal h1'.le]
  rw [← EReal.coe_ennreal_toReal hPf, ← EReal.coe_ennreal_toReal hP1, ← EReal.coe_ennreal_toReal hP2]
  have : ((e' : ℝ≥0∞) : EReal) = ((e' : ℝ) : EReal) := rfl
  rw [this]
  norm_cast
  rw [hPr, hc]
  apply le_of_eq
  ring

lemma sup_conv {ι : Type*} (T T₁ T₂ : ι → EReal) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : ∀ a, T a ≤ (t : EReal) * T₁ a + ((1 - t : ℝ) : EReal) * T₂ a) :
    ⨆ a, T a ≤ (t : EReal) * (⨆ a, T₁ a) + ((1 - t : ℝ) : EReal) * (⨆ a, T₂ a) := by
  refine iSup_le fun a => (h a).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (le_iSup _ a) (EReal.coe_nonneg.mpr ht0)
  · exact mul_le_mul_of_nonneg_left (le_iSup _ a) (EReal.coe_nonneg.mpr (by linarith))

lemma expValue_ne_top (D : Measure ValuePair) [IsProbabilityMeasure D] (a : FakeValue) :
    expValue D a ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂D) (by simp) (lintegral_mono fun v => ?_)
  unfold roundValue
  have h0 := v.2.2.1
  have h1 := v.2.2.2
  have : (v.2 : ℝ) * (if (v.1 : ℝ) < (a.toFun v.2 : ℝ) then 1 else 0) ≤ 1 := by
    split_ifs <;> simp <;> linarith
  simpa using this

end Dev.Convex

theorem chk_dual_separate_convexity (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]
    (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) :
    (∀ g lam₁ lam₂ t : ℝ, 0 ≤ lam₁ → 0 ≤ lam₂ → 0 ≤ t → t ≤ 1 →
      dualFunction fmt D ρL μ (t * lam₁ + (1 - t) * lam₂) g ≤
        (t : EReal) * dualFunction fmt D ρL μ lam₁ g +
          ((1 - t : ℝ) : EReal) * dualFunction fmt D ρL μ lam₂ g) ∧
    (∀ lam g₁ g₂ t : ℝ, 0 ≤ lam → 0 ≤ t → t ≤ 1 →
      dualFunction fmt D ρL μ lam (t * g₁ + (1 - t) * g₂) ≤
        (t : EReal) * dualFunction fmt D ρL μ lam g₁ +
          ((1 - t : ℝ) : EReal) * dualFunction fmt D ρL μ lam g₂) := by
  constructor
  · intro g lam₁ lam₂ t h1 h2 ht0 ht1
    unfold dualFunction
    refine Dev.Convex.sup_conv _ _ _ t ht0 ht1 fun a => ?_
    refine Dev.Convex.term_conv _ (Dev.Convex.expValue_ne_top D a) _ _ _ _ _ _ t ht0 ht1 ?_ ?_
    · have e1 : μ * (t * lam₁ + (1 - t) * lam₂) = t * (μ * lam₁) + (1 - t) * (μ * lam₂) := by ring
      rw [e1, ENNReal.ofReal_add (mul_nonneg ht0 (mul_nonneg hμ h1))
        (mul_nonneg (by linarith) (mul_nonneg hμ h2)), add_mul, ENNReal.ofReal_mul ht0,
        ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ 1 - t), mul_assoc, mul_assoc]
    · ring
  · intro lam g₁ g₂ t h1 ht0 ht1
    unfold dualFunction
    refine Dev.Convex.sup_conv _ _ _ t ht0 ht1 fun a => ?_
    refine Dev.Convex.term_conv _ (Dev.Convex.expValue_ne_top D a) _ _ _ _ _ _ t ht0 ht1 ?_ ?_
    · rw [← add_mul, ← ENNReal.ofReal_add ht0 (by linarith)]; simp
    · ring

end BudgetedAuctionLearning.Robustness
end
theorem solution : type_of% @BudgetedAuctionLearning.Robustness.chk_dual_separate_convexity := @BudgetedAuctionLearning.Robustness.chk_dual_separate_convexity

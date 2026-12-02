-- Prove2me | solution 1 for BudgetedAuctionLearning.Robustness.pacing_budget_identity
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:43:06.650622+00:00
-- url     : https://prove2.me/submissions/a3b63df1-f1c5-4a13-8225-e5ebab5032ef

import Mathlib
import Definitions.hex_f4.hex_78.Def_BudgetedAuctionLearning_Robustness_AuctionModel

section
open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal ENNReal

namespace BudgetedAuctionLearning.Robustness
namespace Dev.Pacing

lemma payL_le (fmt : AuctionFormat) (bO : ℝ≥0) (bL : ℝ) (hb : 0 ≤ bL) :
    auctionPayL fmt bO bL ≤ bL := by
  unfold auctionPayL
  by_cases h : bL < (bO : ℝ)
  · simp [h, hb]
  · cases fmt <;> simp [h] <;> linarith [not_lt.mp h]

lemma inv_step (fmt : AuctionFormat) (ρL η lam₁ : ℝ) (hρL : 0 < ρL) (hη₀ : 0 < η)
    (hη₁ : η < 1) (hlam₁ : 0 ≤ lam₁) (bO : ℕ → ℝ≥0) (vL : ℕ → I) (t : ℕ) :
    0 ≤ pacingController fmt ρL η lam₁ bO vL t ∧
      (lam₁ ≤ ρL → lam₁ ≤ pacingController fmt ρL η lam₁ bO vL t) := by
  induction t with
  | zero => simp [pacingController, hlam₁]
  | succ t ih =>
    obtain ⟨h0, h1⟩ := ih
    set l := pacingController fmt ρL η lam₁ bO vL t with hl
    have hv0 : (0 : ℝ) ≤ (vL t : ℝ) := (vL t).2.1
    have hv1 : (vL t : ℝ) ≤ 1 := (vL t).2.2
    have hp := payL_le fmt (bO t) (l * (vL t : ℝ)) (mul_nonneg h0 hv0)
    have hlv : l * (vL t : ℝ) ≤ l := by nlinarith
    have hnext : pacingController fmt ρL η lam₁ bO vL (t+1) = l + η * (ρL - auctionPayL fmt (bO t) (l * (vL t : ℝ))) := rfl
    have hge : (1 - η) * l + η * ρL ≤ pacingController fmt ρL η lam₁ bO vL (t+1) := by
      rw [hnext]; nlinarith
    refine ⟨by nlinarith, fun h => ?_⟩
    have := h1 h
    rcases le_total l ρL with hc | hc <;> nlinarith

end Dev.Pacing

theorem chk_pacing_budget_identity (fmt : AuctionFormat) (ρL η lam₁ : ℝ) (hρL : 0 < ρL) (hη₀ : 0 < η)
    (hη₁ : η < 1) (hlam₁ : 0 ≤ lam₁) (bO : ℕ → ℝ≥0) (vL : ℕ → I) :
    let lam := pacingController fmt ρL η lam₁ bO vL
    let pay : ℕ → ℝ := fun t => auctionPayL fmt (bO t) (lam t * (vL t : ℝ))
    (∀ t, 0 ≤ lam t) ∧
      (∀ T : ℕ, ∑ t ∈ Finset.range T, pay t = ρL * T + (lam₁ - lam T) / η) ∧
      (lam₁ ≤ ρL → ∀ T : ℕ, ∑ t ∈ Finset.range T, pay t ≤ ρL * T) := by
  intro lam pay
  have hI := Dev.Pacing.inv_step fmt ρL η lam₁ hρL hη₀ hη₁ hlam₁ bO vL
  have hid : ∀ T : ℕ, ∑ t ∈ Finset.range T, pay t = ρL * T + (lam₁ - lam T) / η := by
    intro T
    induction T with
    | zero => simp [lam, pacingController]
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      have : lam (T+1) = lam T + η * (ρL - pay T) := rfl
      rw [this]; push_cast; field_simp; ring
  refine ⟨fun t => (hI t).1, hid, fun h T => ?_⟩
  rw [hid]
  have := (hI T).2 h
  have : (lam₁ - lam T) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη₀.le
  linarith

end BudgetedAuctionLearning.Robustness
end
theorem solution : type_of% @BudgetedAuctionLearning.Robustness.chk_pacing_budget_identity := @BudgetedAuctionLearning.Robustness.chk_pacing_budget_identity

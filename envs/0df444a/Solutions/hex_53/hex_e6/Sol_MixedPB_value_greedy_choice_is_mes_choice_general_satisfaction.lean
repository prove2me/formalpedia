-- Prove2me | solution 1 for MixedPB.value_greedy_choice_is_mes_choice_general_satisfaction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:37:54.793919+00:00
-- url     : https://prove2.me/submissions/dd39d563-1779-48e3-b71b-57582816e3cd

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB
namespace VGMESStart

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma card_pos (I : Instance n P) (q : P) : (0 : ℝ) < (supporters I q).card := by
  exact_mod_cast Finset.card_pos.mpr (I.support_nonempty q)

lemma sum_const_min (I : Instance n P) (μ : P → ℝ) (β σ : ℝ) (q : P) :
    ∑ i ∈ supporters I q, min ((fun _ : Fin n => β) i) (σ * μ q) =
      (supporters I q).card * min β (σ * μ q) := by
  simp [Finset.sum_const]

lemma value_pos (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 < μ p) (q : P) :
    0 < projectValue I μ q := by
  unfold projectValue
  exact div_pos (mul_pos (card_pos I q) (hμ q)) (I.cost_pos q)

lemma rate_ge (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 < μ p) (β : ℝ) (q : P) (σ : ℝ)
    (h : MESRate I μ ⟨∅, fun _ => β⟩ q σ) : 1 / projectValue I μ q ≤ σ := by
  obtain ⟨_, hs⟩ := h
  have hs' : ((supporters I q).card : ℝ) * min β (σ * μ q) = I.cost q := by
    rw [← sum_const_min]; exact hs
  have hN := card_pos I q
  have hm := hμ q
  have hc := I.cost_pos q
  have hle : I.cost q ≤ (supporters I q).card * (σ * μ q) := by
    rw [← hs']
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hN.le
  unfold projectValue
  rw [one_div_div, div_le_iff₀ (mul_pos hN hm)]
  nlinarith

end VGMESStart
end MixedPB

open MixedPB MixedPB.VGMESStart in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 < μ p) (p : P)
    (hmax : ∀ q, AffordableAt I I.budget ∅ q → projectValue I μ q ≤ projectValue I μ p)
    (hpay : I.cost p / ((supporters I p).card : ℝ) ≤ I.budget / n) :
    MESSelects I μ ⟨∅, fun _ => I.budget / n⟩ p (1 / projectValue I μ p) := by
  have hN := card_pos I p
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hvp := value_pos I μ hμ p
  have hmp := hμ p
  have hρμ : 1 / projectValue I μ p * μ p = I.cost p / (supporters I p).card := by
    unfold projectValue; field_simp
  have hrate : MESRate I μ ⟨∅, fun _ => I.budget / n⟩ p (1 / projectValue I μ p) := by
    refine ⟨by positivity, ?_⟩
    rw [sum_const_min, hρμ, min_eq_right hpay]
    field_simp
  refine ⟨⟨by simp, ?_⟩, ⟨hrate, fun σ hσ => rate_ge I μ hμ _ p σ hσ⟩, ?_⟩
  · simp only [SupporterFunds, Finset.sum_const, nsmul_eq_mul]
    rwa [div_le_iff₀ hN, mul_comm] at hpay
  · intro q σ hq hσ
    have hσ' := rate_ge I μ hμ _ q σ hσ.1
    have hfunds : I.cost q ≤ (supporters I q).card * (I.budget / n) := by
      have := hq.2
      simp only [SupporterFunds, Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have hcardle : ((supporters I q).card : ℝ) ≤ n := by
      have := Finset.card_le_univ (supporters I q)
      rw [Fintype.card_fin] at this; exact_mod_cast this
    have haffq : AffordableAt I I.budget ∅ q := by
      refine ⟨by simp, ?_⟩
      simp only [costSet, Finset.sum_empty, zero_add]
      calc I.cost q ≤ (supporters I q).card * (I.budget / n) := hfunds
        _ ≤ n * (I.budget / n) := by
            apply mul_le_mul_of_nonneg_right hcardle
            exact div_nonneg I.budget_pos.le hn.le
        _ = I.budget := by field_simp
    have hle := hmax q haffq
    calc 1 / projectValue I μ p ≤ 1 / projectValue I μ q :=
          one_div_le_one_div_of_le (value_pos I μ hμ q) hle
      _ ≤ σ := hσ'

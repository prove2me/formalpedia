-- Prove2me | solution 1 for MixedPB.greedy_first_choice_is_mes_first_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:18:28.860406+00:00
-- url     : https://prove2.me/submissions/f05e6131-e739-4e6c-aadf-084e20fe8855

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB
namespace GreedyMESStart

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma card_pos (I : Instance n P) (q : P) : (0 : ℝ) < (supporters I q).card := by
  exact_mod_cast Finset.card_pos.mpr (I.support_nonempty q)

lemma sum_const_min (I : Instance n P) (β σ : ℝ) (q : P) :
    ∑ i ∈ supporters I q, min ((fun _ : Fin n => β) i) (σ * I.cost q) =
      (supporters I q).card * min β (σ * I.cost q) := by
  simp [Finset.sum_const]

lemma rate_ge (I : Instance n P) (β : ℝ) (q : P) (σ : ℝ)
    (h : MESRate I I.cost ⟨∅, fun _ => β⟩ q σ) : 1 / ((supporters I q).card : ℝ) ≤ σ := by
  obtain ⟨_, hs⟩ := h
  have hs' : ((supporters I q).card : ℝ) * min β (σ * I.cost q) = I.cost q := by
    rw [← sum_const_min]; exact hs
  have hN := card_pos I q
  have hc := I.cost_pos q
  have hm : I.cost q / (supporters I q).card ≤ σ * I.cost q := by
    rw [div_le_iff₀ hN]
    have := min_le_right β (σ * I.cost q)
    nlinarith
  rw [div_le_iff₀ hN] at hm
  rw [div_le_iff₀ hN]
  nlinarith

end GreedyMESStart
end MixedPB

open MixedPB MixedPB.GreedyMESStart in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (p : P)
    (hgreedy : MaxSupportAffordable I I.budget ∅ p)
    (hpay : I.cost p / ((supporters I p).card : ℝ) ≤ I.budget / n) :
    MESSelects I I.cost ⟨∅, fun _ => I.budget / n⟩ p (1 / ((supporters I p).card : ℝ)) := by
  have hN := card_pos I p
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hrate : MESRate I I.cost ⟨∅, fun _ => I.budget / n⟩ p (1 / ((supporters I p).card : ℝ)) := by
    refine ⟨by positivity, ?_⟩
    rw [sum_const_min]
    have : 1 / ((supporters I p).card : ℝ) * I.cost p = I.cost p / (supporters I p).card := by
      field_simp
    rw [this, min_eq_right hpay]
    field_simp
  refine ⟨⟨by simp, ?_⟩, ⟨hrate, fun σ hσ => rate_ge I _ p σ hσ⟩, ?_⟩
  · simp only [SupporterFunds, Finset.sum_const, nsmul_eq_mul]
    rwa [div_le_iff₀ hN, mul_comm] at hpay
  · intro q σ hq hσ
    have hσ' := rate_ge I _ q σ hσ.1
    have hNq := card_pos I q
    -- q is affordable for Greedy: c(q) ≤ |N_q| B/n ≤ B
    have hfunds : I.cost q ≤ (supporters I q).card * (I.budget / n) := by
      have := hq.2
      simp only [SupporterFunds, Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have hcardle : ((supporters I q).card : ℝ) ≤ n := by
      have := Finset.card_le_univ (supporters I q)
      rw [Fintype.card_fin] at this; exact_mod_cast this
    have haff : AffordableAt I I.budget ∅ q := by
      refine ⟨by simp, ?_⟩
      simp only [costSet, Finset.sum_empty, zero_add]
      calc I.cost q ≤ (supporters I q).card * (I.budget / n) := hfunds
        _ ≤ n * (I.budget / n) := by
            apply mul_le_mul_of_nonneg_right hcardle
            exact div_nonneg I.budget_pos.le hn.le
        _ = I.budget := by field_simp
    have hle : ((supporters I q).card : ℝ) ≤ (supporters I p).card := by
      exact_mod_cast hgreedy.2 q haff
    calc 1 / ((supporters I p).card : ℝ) ≤ 1 / (supporters I q).card :=
          one_div_le_one_div_of_le hNq hle
      _ ≤ σ := hσ'

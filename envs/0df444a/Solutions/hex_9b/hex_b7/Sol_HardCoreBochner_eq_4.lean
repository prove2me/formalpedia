-- Prove2me | solution 1 for HardCoreBochner.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:29:13.381888+00:00
-- url     : https://prove2.me/submissions/a7a489cf-aeb8-44d2-ac8b-492405abbacf

import Definitions.hex_64.hex_9f.Def_HardCoreBochner_rmax
import Theorems.hex_97.hex_80.Thm_HardCoreBochner_comparison_display

section
namespace HardCoreBochner

open scoped BigOperators

theorem chk_eq_4 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (μ : (V → Bool) → ℝ) (hμ : IsDownClosedLaw μ) (γ : ℝ)
    (hgap : ∀ f : (V → Bool) → ℝ, γ * var μ f ≤ ip μ f (fun σ => -gen μ f σ))
    (f : (V → Bool) → ℝ) :
    γ / ((1 + rmax μ) * Fintype.card V) * var μ f ≤ dirP μ (MarkovMixing.glauber μ) f := by
  obtain ⟨h1, h2, h3⟩ := comparison_display μ hμ f
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hrm : 0 ≤ rmax μ := by
    have : ∃ σ, 0 < μ σ := by
      by_contra h; push Not at h
      have : ∑ σ, μ σ = 0 := Finset.sum_eq_zero (fun σ _ => le_antisymm (h σ) (hμ.nonneg σ))
      linarith [hμ.sum_eq_one]
    obtain ⟨σ, hσ⟩ := this
    obtain ⟨v⟩ := ‹Nonempty V›
    have hr : 0 ≤ rate μ v σ := by
      unfold rate; split_ifs
      · exact div_nonneg (hμ.nonneg _) (hμ.nonneg _)
      · exact le_rfl
    exact le_trans hr (le_ciSup (f := fun p : {σ : V → Bool // 0 < μ σ} × V => rate μ p.2 p.1.1)
      (Finite.bddAbove_range _) (⟨⟨σ, hσ⟩, v⟩ : {σ : V → Bool // 0 < μ σ} × V))
  have hpos : 0 < (1 + rmax μ) * Fintype.card V := by positivity
  rw [h1]
  refine le_trans ?_ h2
  rw [h3, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hgap f) hpos.le

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_eq_4 := @HardCoreBochner.chk_eq_4

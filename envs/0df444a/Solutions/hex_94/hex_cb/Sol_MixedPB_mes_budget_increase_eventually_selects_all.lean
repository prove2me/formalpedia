-- Prove2me | solution 1 for MixedPB.mes_budget_increase_eventually_selects_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:57:31.937288+00:00
-- url     : https://prove2.me/submissions/bf47ab77-c2f9-4a47-9c26-c3f99eb3d100

import Theorems.hex_16.hex_05.Thm_MixedPB_mes_selects_all_of_rich_voters
import Theorems.hex_5e.hex_e9.Thm_MixedPB_rebalanced_budget_lower_bound
import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀ : Finset P)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ π b, IsExAnteIncrease I P₀ α β x π b →
      ∀ Pstar, IsMESOutcome I μ P₀ b Pstar →
        Pstar = Finset.univ ∧
          (ExhaustiveAt I I.budget Pstar ∨ ¬ FeasibleAt I I.budget Pstar) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  set K := (n : ℝ) * (costSet I Finset.univ + costSet I P₀)
  refine ⟨⌈K / β⌉₊, fun x hx π b hpre Pstar hout => ?_⟩
  have hxK : K ≤ x * β := by
    have h1 : K / β ≤ (x : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hx)
    have := (div_le_iff₀ hβ).mp h1
    linarith
  have hbig : ∀ i, costSet I Finset.univ ≤ b i := by
    intro i
    have hlow := (rebalanced_budget_lower_bound I P₀ (IncreasedShare I α β x) π b hpre i).2
    have hshare : IncreasedShare I α β x * I.budget / n =
        (α * I.budget + x * β) / n := by
      unfold IncreasedShare; congr 1; field_simp
    rw [hshare] at hlow
    have h2 : costSet I Finset.univ + costSet I P₀ ≤ (α * I.budget + x * β) / n := by
      rw [le_div_iff₀ hn]
      have : 0 ≤ α * I.budget := mul_nonneg hα hB.le
      simp only [K] at hxK
      nlinarith
    linarith
  have hall := mes_selects_all_of_rich_voters I μ hμ P₀ b hbig Pstar hout
  refine ⟨hall, ?_⟩
  by_cases hf : FeasibleAt I I.budget Pstar
  · left
    intro p hp
    exact absurd (hall ▸ Finset.mem_univ p) hp
  · exact Or.inr hf

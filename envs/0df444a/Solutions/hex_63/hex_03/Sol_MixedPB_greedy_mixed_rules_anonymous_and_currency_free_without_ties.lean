-- Prove2me | solution 1 for MixedPB.greedy_mixed_rules_anonymous_and_currency_free_without_ties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:54:26.549181+00:00
-- url     : https://prove2.me/submissions/fe65d2b5-d769-451a-96ab-c4a0583d11f4

import Theorems.hex_b5.hex_23.Thm_MixedPB_greedy_rules_anonymous
import Theorems.hex_97.hex_09.Thm_MixedPB_greedy_rules_invariant_under_change_of_currency
import Theorems.hex_2c.hex_0f.Thm_MixedPB_greedy_outcomes_unique_without_ties
import Theorems.hex_63.hex_33.Thm_MixedPB_mixed_run_transfer_of_componentwise_invariance

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hinj : Function.Injective fun p => (supporters I p).card)
    (rules : List (VotingRule n P))
    (hR : ∀ R ∈ rules, ∃ v : GreedyVariant, ∀ J B S, IsGreedyOutcome J v B S (R J B S))
    (budgets : List ℝ) (P₀ Pstar : Finset P) :
    (∀ (I' : Instance n P) (τ : Fin n ≃ Fin n),
      (∀ i, I'.approvals i = I.approvals (τ i)) → I'.cost = I.cost →
      (MixedRun I' rules budgets P₀ Pstar ↔ MixedRun I rules budgets P₀ Pstar)) ∧
    (∀ (I' : Instance n P) (s : ℝ), 0 < s → I'.approvals = I.approvals →
      (∀ p, I'.cost p = s * I.cost p) →
      (MixedRun I' rules (budgets.map fun B => s * B) P₀ Pstar ↔
        MixedRun I rules budgets P₀ Pstar)) := by
  constructor
  · intro I' τ happ hcost
    have hcard : ∀ p, (supporters I' p).card = (supporters I p).card := by
      intro p
      unfold supporters
      rw [Finset.card_filter, Finset.card_filter]
      simp only [happ]
      exact Equiv.sum_comp τ (fun j => if p ∈ I.approvals j then 1 else 0)
    have hinj' : Function.Injective fun p => (supporters I' p).card := by
      intro p q h; simp only [hcard] at h; exact hinj h
    have heq : ∀ R ∈ rules, ∀ B S, R I' (id B) S = R I B S := by
      intro R hRm B S
      obtain ⟨v, hv⟩ := hR R hRm
      have h1 := ((greedy_rules_anonymous I I' τ happ hcost B S (R I B S)).1 v).2 (hv I B S)
      exact (greedy_outcomes_unique_without_ties I').1 hinj' v B _ _ _ (hv I' B _) h1
    have := mixed_run_transfer_of_componentwise_invariance I I' id rules budgets heq P₀ Pstar
    rwa [List.map_id] at this
  · intro I' s hs happ hcost
    have hsupp : ∀ p, supporters I' p = supporters I p := by
      intro p; unfold supporters; rw [happ]
    have hinj' : Function.Injective fun p => (supporters I' p).card := by
      intro p q h; simp only [hsupp] at h; exact hinj h
    have heq : ∀ R ∈ rules, ∀ B S, R I' ((fun B => s * B) B) S = R I B S := by
      intro R hRm B S
      obtain ⟨v, hv⟩ := hR R hRm
      have h1 := ((greedy_rules_invariant_under_change_of_currency I I' s hs happ hcost B S
        (R I B S)).1 v).2 (hv I B S)
      exact (greedy_outcomes_unique_without_ties I').1 hinj' v (s * B) _ _ _ (hv I' _ _) h1
    exact mixed_run_transfer_of_componentwise_invariance I I' (fun B => s * B) rules budgets heq
      P₀ Pstar

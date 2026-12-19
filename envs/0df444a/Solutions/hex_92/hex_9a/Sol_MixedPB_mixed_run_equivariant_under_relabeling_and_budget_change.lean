-- Prove2me | solution 1 for MixedPB.mixed_run_equivariant_under_relabeling_and_budget_change
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:26:53.752319+00:00
-- url     : https://prove2.me/submissions/f6ef068b-fcb4-4385-8f88-6100866785b8

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB

namespace MixedEquiv

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma fwd (I I' : Instance n P) (f : ℝ → ℝ) (σ : P ≃ P) :
    ∀ (rules : List (VotingRule n P)) (budgets : List ℝ) (S U : Finset P),
      (∀ R ∈ rules, ∀ B S, R I' (f B) (S.map σ.toEmbedding) = (R I B S).map σ.toEmbedding) →
      MixedRun I rules budgets S U →
        MixedRun I' rules (budgets.map f) (S.map σ.toEmbedding) (U.map σ.toEmbedding) := by
  intro rules budgets S U hR h
  induction h with
  | nil S => exact MixedRun.nil _
  | cons R B rs bs S T U hstep _ ih =>
      refine MixedRun.cons R (f B) rs (bs.map f) _ (T.map σ.toEmbedding) _ ?_
        (ih fun R' hR' => hR R' (List.mem_cons_of_mem _ hR'))
      rw [hR R List.mem_cons_self, hstep]

lemma bwd (I I' : Instance n P) (f : ℝ → ℝ) (σ : P ≃ P) :
    ∀ (rules : List (VotingRule n P)) (budgets : List ℝ) (S U : Finset P) (S' U' : Finset P),
      (∀ R ∈ rules, ∀ B S, R I' (f B) (S.map σ.toEmbedding) = (R I B S).map σ.toEmbedding) →
      S' = S.map σ.toEmbedding → U' = U.map σ.toEmbedding →
      MixedRun I' rules (budgets.map f) S' U' → MixedRun I rules budgets S U := by
  intro rules
  induction rules with
  | nil =>
      intro budgets S U S' U' _ hS hU h
      cases budgets with
      | nil =>
          cases h
          have : S = U := Finset.map_injective σ.toEmbedding (hS.symm.trans hU)
          subst this; exact MixedRun.nil S
      | cons b bs => cases h
  | cons R rs ih =>
      intro budgets S U S' U' hR hS hU h
      cases budgets with
      | nil => cases h
      | cons b bs =>
          cases h with
          | cons _ _ _ _ _ T' _ hstep hrest =>
              refine MixedRun.cons R b rs bs S (R I b S) U rfl ?_
              refine ih bs (R I b S) U T' U' (fun R' hR' => hR R' (List.mem_cons_of_mem _ hR'))
                ?_ hU hrest
              rw [hstep, hS, hR R List.mem_cons_self]

end MixedEquiv

open MixedEquiv in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (f : ℝ → ℝ) (σ : P ≃ P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (hR : ∀ R ∈ rules, ∀ B S,
      R I' (f B) (S.map σ.toEmbedding) = (R I B S).map σ.toEmbedding)
    (P₀ Pstar : Finset P) :
    MixedRun I' rules (budgets.map f) (P₀.map σ.toEmbedding) (Pstar.map σ.toEmbedding) ↔
      MixedRun I rules budgets P₀ Pstar :=
  ⟨bwd I I' f σ rules budgets P₀ Pstar _ _ hR rfl rfl, fwd I I' f σ rules budgets P₀ Pstar hR⟩

-- Prove2me | solution 1 for MixedPB.mixed_run_transfer_of_componentwise_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:00:46.402698+00:00
-- url     : https://prove2.me/submissions/a819af08-b9a0-4676-8cd7-888b065aa34f

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB

namespace MixedTransfer

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma fwd (I I' : Instance n P) (f : ℝ → ℝ) :
    ∀ (rules : List (VotingRule n P)) (budgets : List ℝ) (S U : Finset P),
      (∀ R ∈ rules, ∀ B S, R I' (f B) S = R I B S) →
      MixedRun I rules budgets S U → MixedRun I' rules (budgets.map f) S U := by
  intro rules budgets S U hR h
  induction h with
  | nil S => exact MixedRun.nil S
  | cons R B rs bs S T U hstep _ ih =>
      refine MixedRun.cons R (f B) rs (bs.map f) S T U ?_
        (ih fun R' hR' => hR R' (List.mem_cons_of_mem _ hR'))
      rw [hR R List.mem_cons_self]; exact hstep

lemma bwd (I I' : Instance n P) (f : ℝ → ℝ) :
    ∀ (rules : List (VotingRule n P)) (budgets : List ℝ) (S U : Finset P),
      (∀ R ∈ rules, ∀ B S, R I' (f B) S = R I B S) →
      MixedRun I' rules (budgets.map f) S U → MixedRun I rules budgets S U := by
  intro rules
  induction rules with
  | nil =>
      intro budgets S U _ h
      cases budgets with
      | nil => cases h; exact MixedRun.nil S
      | cons b bs => cases h
  | cons R rs ih =>
      intro budgets S U hR h
      cases budgets with
      | nil => cases h
      | cons b bs =>
          cases h with
          | cons _ _ _ _ _ T _ hstep hrest =>
              refine MixedRun.cons R b rs bs S T U ?_
                (ih bs T U (fun R' hR' => hR R' (List.mem_cons_of_mem _ hR')) hrest)
              rw [← hR R List.mem_cons_self]; exact hstep

end MixedTransfer

open MixedTransfer in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (f : ℝ → ℝ) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (hR : ∀ R ∈ rules, ∀ B S, R I' (f B) S = R I B S) (P₀ Pstar : Finset P) :
    MixedRun I' rules (budgets.map f) P₀ Pstar ↔ MixedRun I rules budgets P₀ Pstar :=
  ⟨bwd I I' f rules budgets P₀ Pstar hR, fwd I I' f rules budgets P₀ Pstar hR⟩

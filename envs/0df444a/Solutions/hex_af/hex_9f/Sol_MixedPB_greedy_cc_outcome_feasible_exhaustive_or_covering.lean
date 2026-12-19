-- Prove2me | solution 1 for MixedPB.greedy_cc_outcome_feasible_exhaustive_or_covering
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:24:36.975886+00:00
-- url     : https://prove2.me/submissions/628d8151-2682-468f-ae3c-31619a96bb76

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ Pstar : Finset P)
    (h : IsGreedyCCOutcome I B P₀ Pstar) :
    P₀ ⊆ Pstar ∧ (costSet I P₀ ≤ B → costSet I Pstar ≤ B) ∧
      (ExhaustiveAt I B Pstar ∨ ∀ i, (I.approvals i ∩ Pstar).Nonempty) := by
  unfold IsGreedyCCOutcome at h
  induction h with
  | stop S hstop => exact ⟨subset_rfl, id, hstop⟩
  | step S T p _ haff _ _ ih =>
      obtain ⟨hsub, hcost, hend⟩ := ih
      refine ⟨(Finset.subset_insert p S).trans hsub, fun _ => hcost ?_, hend⟩
      have h2 := haff.2
      unfold costSet at h2 ⊢
      rw [Finset.sum_insert haff.1]
      linarith

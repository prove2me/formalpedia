-- Prove2me | solution 1 for MixedPB.greedy_rule_is_exhaustive_and_completes_mixed_rules
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:45:03.359648+00:00
-- url     : https://prove2.me/submissions/34411cdb-5356-4a6c-be7d-cb6938812094

import Theorems.hex_dc.hex_8c.Thm_MixedPB_greedy_outcome_feasible
import Theorems.hex_50.hex_a9.Thm_MixedPB_mixed_rule_with_exhaustive_completion_is_exhaustive

set_option autoImplicit false

open MixedPB

namespace GExh

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma standard_run_exhaustive (I : Instance n P) (B : ℝ) (S T : Finset P)
    (h : GreedyRun I B .standard S T) : ExhaustiveAt I B T := by
  induction h with
  | stop _ hstop => exact hstop
  | stop_early _ _ hv _ _ => cases hv
  | step_standard _ _ _ _ _ _ ih => exact ih
  | step_early _ _ _ hv _ _ _ _ => cases hv

end GExh

open GExh in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (G : VotingRule n P) (hG : ∀ I B S, IsGreedyOutcome I .standard B S (G I B S)) :
    IsExhaustiveRule G ∧
    ∀ (I : Instance n P) (rs : List (VotingRule n P)) (bs : List ℝ) (B : ℝ) (P₀ Pstar : Finset P),
      IsMixedExecution I (rs ++ [G]) (bs ++ [B]) P₀ Pstar → ExhaustiveAt I B Pstar := by
  have hrule : IsExhaustiveRule G := by
    refine ⟨fun I B S hadm => ?_, fun I B S _ => standard_run_exhaustive I B S _ (hG I B S)⟩
    obtain ⟨hc, hs⟩ := greedy_outcome_feasible I .standard B S (G I B S) (hG I B S) hadm.2.2
    exact ⟨hs, hc⟩
  exact ⟨hrule, fun I rs bs B P₀ Pstar h =>
    mixed_rule_with_exhaustive_completion_is_exhaustive I rs G bs B P₀ Pstar hrule h⟩

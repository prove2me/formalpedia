-- Prove2me | solution 1 for MixedPB.standard_greedy_run_has_early_stopping_prefix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:57.432714+00:00
-- url     : https://prove2.me/submissions/905ad57b-065a-487f-9064-b42ac2222654

import Theorems.hex_ff.hex_42.Thm_MixedPB_mixing_early_stopping_greedy_with_greedy_is_greedy

set_option autoImplicit false

open MixedPB

namespace GPrefix

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma run_mono (I : Instance n P) (B : ℝ) (v : GreedyVariant) (S T : Finset P)
    (h : GreedyRun I B v S T) : S ⊆ T := by
  induction h with
  | stop _ _ => exact subset_rfl
  | stop_early _ _ _ _ _ => exact subset_rfl
  | step_standard S T p _ _ _ ih => exact (Finset.subset_insert p S).trans ih
  | step_early S T p _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih

end GPrefix

open GPrefix in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ T : Finset P)
    (h : IsGreedyOutcome I .standard B P₀ T) :
    ∃ E, IsGreedyOutcome I .earlyStopping B P₀ E ∧ P₀ ⊆ E ∧ E ⊆ T ∧
      IsGreedyOutcome I .standard B E T := by
  obtain ⟨E, h1, h2⟩ :=
    (mixing_early_stopping_greedy_with_greedy_is_greedy I B B le_rfl P₀ T).1 h
  exact ⟨E, h1, run_mono I B _ _ _ h1, run_mono I B _ _ _ h2, h2⟩

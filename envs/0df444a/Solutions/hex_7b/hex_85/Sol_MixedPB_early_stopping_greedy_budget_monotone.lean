-- Prove2me | solution 1 for MixedPB.early_stopping_greedy_budget_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:02:41.679689+00:00
-- url     : https://prove2.me/submissions/53552034-558e-473b-9586-0ee68f086085

import Theorems.hex_83.hex_4a.Thm_MixedPB_exists_greedy_early_stopping_outcome
import Theorems.hex_1f.hex_fe.Thm_MixedPB_early_stopping_greedy_split_is_early_stopping_greedy

set_option autoImplicit false

open MixedPB

namespace ESMono

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma run_mono (I : Instance n P) (B : ℝ) (v : GreedyVariant) (S T : Finset P)
    (h : GreedyRun I B v S T) : S ⊆ T := by
  induction h with
  | stop _ _ => exact subset_rfl
  | stop_early _ _ _ _ _ => exact subset_rfl
  | step_standard S T p _ _ _ ih => exact (Finset.subset_insert p S).trans ih
  | step_early S T p _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih

end ESMono

open ESMono in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B₁ B₂ : ℝ) (hB : B₁ ≤ B₂) (P₀ : Finset P) :
    (∀ T, IsGreedyOutcome I .earlyStopping B₁ P₀ T →
      ∃ U, IsGreedyOutcome I .earlyStopping B₂ P₀ U ∧ T ⊆ U) ∧
    (∀ U, IsGreedyOutcome I .earlyStopping B₂ P₀ U →
      ∃ T, IsGreedyOutcome I .earlyStopping B₁ P₀ T ∧ T ⊆ U) := by
  constructor
  · intro T hT
    obtain ⟨U, hU⟩ := exists_greedy_early_stopping_outcome I B₂ T
    exact ⟨U, (early_stopping_greedy_split_is_early_stopping_greedy I B₁ B₂ hB P₀ U).2 ⟨T, hT, hU⟩,
      run_mono I B₂ _ _ _ hU⟩
  · intro U hU
    obtain ⟨T, hT, hTU⟩ := (early_stopping_greedy_split_is_early_stopping_greedy I B₁ B₂ hB P₀ U).1 hU
    exact ⟨T, hT, run_mono I B₂ _ _ _ hTU⟩

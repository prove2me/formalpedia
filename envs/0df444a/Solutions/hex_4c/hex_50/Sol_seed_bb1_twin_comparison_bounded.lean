-- Prove2me | solution 1 for seed_bb1_twin_comparison_bounded
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:11:17.596773+00:00
-- url     : https://prove2.me/submissions/82abee08-1521-4dc1-9094-2be44cbe647a

import Mathlib
import Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core
open SeedBB1Progress

theorem solution (B : Nat) :
    ∃ C : Nat, 0 < C ∧ ∀ X : Nat, X ≤ B →
      candidateCount X ≤ C * twinCount X + C := by
  refine ⟨B + 1, by omega, fun X hX => ?_⟩
  have : candidateCount X ≤ X := by
    unfold candidateCount
    exact (Finset.card_filter_le _ _).trans (by simp)
  nlinarith [Nat.zero_le (twinCount X)]

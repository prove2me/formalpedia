-- Prove2me | solution 2 for AbelianRamsey.split_leading_false
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:22:44.562907+00:00
-- url     : https://prove2.me/submissions/e4999cde-48ee-4804-bf9c-86176bc9ee8e

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution : ∀ (u : List Bool),
    true ∈ u → ∃ t rest, u = List.replicate t false ++ [true] ++ rest := by
  intro u hmem
  induction u with
  | nil => cases hmem
  | cons x xs ih =>
    cases x
    · have hmem' : true ∈ xs := by
        simp only [List.mem_cons] at hmem
        rcases hmem with h | h
        · cases h
        · exact h
      rcases ih hmem' with ⟨t, rest, heq⟩
      refine ⟨t + 1, rest, ?_⟩
      rw [List.replicate_succ, heq]; rfl
    · exact ⟨0, xs, rfl⟩

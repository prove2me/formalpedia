-- Prove2me | solution 2 for AbelianRamsey.split_leading_true
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:23:12.299473+00:00
-- url     : https://prove2.me/submissions/2cf6ee07-2ae9-420c-9fa1-5335e242a8b2

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution : ∀ (u : List Bool),
    false ∈ u → ∃ t rest, u = List.replicate t true ++ [false] ++ rest := by
  intro u hmem
  induction u with
  | nil => cases hmem
  | cons x xs ih =>
    cases x
    · exact ⟨0, xs, rfl⟩
    · have hmem' : false ∈ xs := by
        simp only [List.mem_cons] at hmem
        rcases hmem with h | h
        · cases h
        · exact h
      rcases ih hmem' with ⟨t, rest, heq⟩
      refine ⟨t + 1, rest, ?_⟩
      rw [List.replicate_succ, heq]; rfl

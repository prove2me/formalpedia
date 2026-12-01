-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.labelLtComplementV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:24:44.903476+00:00
-- url     : https://prove2.me/submissions/b8399586-3fa4-4f4d-8c6f-1b7d4df72237

import Mathlib
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    {E : Type} (s : NNReal) : {a : NNReal × E | s < a.1} = {a : NNReal × E | a.1 ≤ s}ᶜ := by
  ext ⟨x, e⟩
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
  exact ⟨fun h hs => lt_irrefl s (lt_of_lt_of_le h hs), fun h => lt_of_not_ge h⟩

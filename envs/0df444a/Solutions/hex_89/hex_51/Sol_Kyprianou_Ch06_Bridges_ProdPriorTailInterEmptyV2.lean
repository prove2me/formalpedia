-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorTailInterEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:46:43.425727+00:00
-- url     : https://prove2.me/submissions/53913597-f0a1-44c3-9e95-41e4a30d2b72

import Mathlib
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    ({a : NNReal × E | a.1 ≤ s} ∩ {a : NNReal × E | s < a.1} : Set (NNReal × E)) = ∅ := by
  ext x
  simp only [Set.mem_inter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨hle, hlt⟩ := hx
  exact (lt_irrefl x.1) (lt_of_le_of_lt hle hlt)

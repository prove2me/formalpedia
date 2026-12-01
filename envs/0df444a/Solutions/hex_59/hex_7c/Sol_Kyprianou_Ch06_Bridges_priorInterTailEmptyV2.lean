-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorInterTailEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:26:53.544972+00:00
-- url     : https://prove2.me/submissions/b8dbda09-a469-4619-bc6f-449fb7fae288

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
set_option autoImplicit false
open scoped NNReal
open Kyprianou.Ch06
theorem solution (s : NNReal) : {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨h1, h2⟩ := h
  simp only [Set.mem_ofPred_eq] at h1 h2
  exact lt_irrefl _ (lt_of_le_of_lt h1 h2)

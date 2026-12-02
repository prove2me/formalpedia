-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectEmptyBothV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:58:04.789572+00:00
-- url     : https://prove2.me/submissions/f8d3b84a-e956-49e7-87fb-f4f4a4c97cb9

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem solution :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (∅ : Set NNReal) ∧ a.2 ∈ (∅ : Set ExcursionMarkV2)} = ∅ := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and]

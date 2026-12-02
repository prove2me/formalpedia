-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:28:01.498163+00:00
-- url     : https://prove2.me/submissions/a585ac78-761c-4324-adf7-dca1716bd2da

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem solution :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ (Set.univ : Set NNReal) ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)} = Set.univ) := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_univ, and_self]

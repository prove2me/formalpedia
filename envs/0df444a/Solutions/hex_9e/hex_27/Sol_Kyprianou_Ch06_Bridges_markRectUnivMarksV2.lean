-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectUnivMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:59:48.833581+00:00
-- url     : https://prove2.me/submissions/bfa23252-61a9-407d-bfca-a4606390d88f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem solution (s : Set NNReal) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ s ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)} = s ×ˢ Set.univ := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_univ, and_true, Set.mem_prod]

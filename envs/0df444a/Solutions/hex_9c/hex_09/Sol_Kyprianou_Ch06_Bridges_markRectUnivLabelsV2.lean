-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectUnivLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:59:17.038988+00:00
-- url     : https://prove2.me/submissions/cfdb9c95-743a-459d-8df6-409bcb61f037

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem solution (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (Set.univ : Set NNReal) ∧ a.2 ∈ m} = Set.univ ×ˢ m := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_prod]

-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.markRectUnivMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:09.60077+00:00
-- url     : https://prove2.me/submissions/9444b61a-f3ab-45d7-8a73-d1bc520a1540

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (s : Set NNReal) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ s ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)} = s ×ˢ Set.univ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.markRectEmptyBothV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:26.476334+00:00
-- url     : https://prove2.me/submissions/731446b3-9c08-48bf-a41a-9128dbbf89fa

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (∅ : Set NNReal) ∧ a.2 ∈ (∅ : Set ExcursionMarkV2)} = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

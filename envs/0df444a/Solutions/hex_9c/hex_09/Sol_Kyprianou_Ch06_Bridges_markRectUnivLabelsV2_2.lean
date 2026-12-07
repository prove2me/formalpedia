-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.markRectUnivLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:09.645241+00:00
-- url     : https://prove2.me/submissions/fddf2106-8998-45d2-a60c-b562a0902575

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (Set.univ : Set NNReal) ∧ a.2 ∈ m} = Set.univ ×ˢ m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

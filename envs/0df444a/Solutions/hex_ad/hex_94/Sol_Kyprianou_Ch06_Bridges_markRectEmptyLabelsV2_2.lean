-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.markRectEmptyLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:00.304945+00:00
-- url     : https://prove2.me/submissions/66a2a9a9-e03e-4ffa-a540-2c2db216931f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (∅ : Set NNReal) ∧ a.2 ∈ m} = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

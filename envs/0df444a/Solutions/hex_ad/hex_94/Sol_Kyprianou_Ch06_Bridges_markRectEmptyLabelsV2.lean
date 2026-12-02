-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectEmptyLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:55:01.943153+00:00
-- url     : https://prove2.me/submissions/09acab58-3dd7-4602-b2de-233b383f49b4

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (∅ : Set NNReal) ∧ a.2 ∈ m} = ∅ := by
  ext a
  simp

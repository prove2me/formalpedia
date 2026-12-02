-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.disjointPriorTailMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:31:02.643313+00:00
-- url     : https://prove2.me/submissions/a3412d97-0863-436b-958a-295bf19ff110

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (s : NNReal) :
    Disjoint {a : NNReal × ExcursionMarkV2 | a.1 <= s} {a : NNReal × ExcursionMarkV2 | s < a.1} := by
  rw [Set.disjoint_left]
  intro a ha hb
  simp only [Set.mem_ofPred_eq] at ha hb
  exact absurd (lt_of_le_of_lt ha hb) (lt_irrefl _)

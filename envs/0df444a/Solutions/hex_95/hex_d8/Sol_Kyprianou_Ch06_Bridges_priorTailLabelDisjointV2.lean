-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailLabelDisjointV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:58:27.405732+00:00
-- url     : https://prove2.me/submissions/4130c516-d3cb-4df8-8622-7d0c5d781f11

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (s : NNReal) :
    Disjoint ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} :
      Set (NNReal × ExcursionMarkV2)) ({a : NNReal × ExcursionMarkV2 | s < a.1} :
      Set (NNReal × ExcursionMarkV2)) := by
  rw [Set.disjoint_left]
  rintro a ha1 ha2
  simp only [Set.mem_setOf_eq] at ha1 ha2
  exact (lt_irrefl _ (lt_of_le_of_lt ha1 ha2))

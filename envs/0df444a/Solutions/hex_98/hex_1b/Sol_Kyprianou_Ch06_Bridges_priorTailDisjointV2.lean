-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailDisjointV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:22:45.156165+00:00
-- url     : https://prove2.me/submissions/8ce45ad1-3a4b-48e4-bb7f-01b896dfd3d2

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s : NNReal) :
    Disjoint ({a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × Kyprianou.Ch06.ExcursionMarkV2))
      ({a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} : Set (NNReal × Kyprianou.Ch06.ExcursionMarkV2)) := by
  rw [Set.disjoint_left]
  intro a ha hb
  simp only [Set.mem_ofPred_eq] at ha hb
  exact lt_irrefl _ (lt_of_le_of_lt ha hb)

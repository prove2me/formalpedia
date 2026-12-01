-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:59:12.874695+00:00
-- url     : https://prove2.me/submissions/bbdc0eaf-34b9-4500-8aa6-9327c299daeb

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s s2 : NNReal) (h : s ≤ s2) :
    {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s2 < a.1} ⊆ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} := by
  intro a ha
  simp only [Set.mem_setOf_eq] at ha ⊢
  exact lt_of_le_of_lt h ha

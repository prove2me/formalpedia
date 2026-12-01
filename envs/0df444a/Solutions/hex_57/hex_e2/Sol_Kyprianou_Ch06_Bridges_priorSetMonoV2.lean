-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorSetMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:59:24.237991+00:00
-- url     : https://prove2.me/submissions/556975ea-d6cc-45e0-9342-11e84b630aa8

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s s2 : NNReal) (h : s ≤ s2) :
    {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ⊆ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s2} := by
  intro a ha
  simp only [Set.mem_setOf_eq] at ha ⊢
  exact le_trans ha h

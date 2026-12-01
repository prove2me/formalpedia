-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.labelLeZeroEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:21:29.245447+00:00
-- url     : https://prove2.me/submissions/a12a9a29-7923-4c0d-b98d-aab53587b3bf

import Mathlib
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    {E : Type} : {a : NNReal × E | a.1 ≤ 0} = {a : NNReal × E | a.1 = 0} := by
  ext ⟨x, e⟩
  simp only [Set.mem_setOf_eq]
  exact ⟨fun h => le_antisymm h zero_le, fun h => h.le⟩

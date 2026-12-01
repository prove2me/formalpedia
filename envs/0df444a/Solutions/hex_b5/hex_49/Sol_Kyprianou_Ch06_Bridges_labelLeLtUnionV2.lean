-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.labelLeLtUnionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:26:14.731931+00:00
-- url     : https://prove2.me/submissions/24911335-d895-4878-92ce-5858f863e57b

import Mathlib
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    {E : Type} (s : NNReal) : {a : NNReal × E | a.1 ≤ s} ∪ {a : NNReal × E | s < a.1} = Set.univ := by
  ext a
  obtain ⟨x, e⟩ := a
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  by_cases h : x ≤ s
  · exact Or.inl h
  · exact Or.inr (lt_of_not_ge h)

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.labelPosLeDisjointV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:21:40.257831+00:00
-- url     : https://prove2.me/submissions/33f04037-4d0b-40de-abfd-45d0d184f00b

import Mathlib
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    {E : Type} : Disjoint ({a : NNReal × E | 0 < a.1} : Set (NNReal × E)) {a : NNReal × E | a.1 ≤ 0} := by
  rw [Set.disjoint_left]
  rintro ⟨x, e⟩ hx hx2
  simp only [Set.mem_setOf_eq] at hx hx2
  exact lt_irrefl 0 (lt_of_lt_of_le hx hx2)

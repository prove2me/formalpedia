-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.unionComplV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:23:53.911154+00:00
-- url     : https://prove2.me/submissions/71eabc10-7d46-4f58-bd8c-1aeb6f7c3c38

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (A : Set α) : A ∪ Set.compl A = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_compl, Set.mem_univ, iff_true]
  exact em (x ∈ A)

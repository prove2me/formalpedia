-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailPriorComplV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:29:57.301587+00:00
-- url     : https://prove2.me/submissions/40bbcb19-1c32-45e8-a4e3-9f8d2e9bbb0f

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    {a : NNReal × E | s < a.1}ᶜ = {a | a.1 ≤ s} := by
  ext a
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  exact not_lt

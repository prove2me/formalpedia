-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorTailComplV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:28:22.086229+00:00
-- url     : https://prove2.me/submissions/8f48c65b-c78a-4529-a230-65c77c3214e0

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    {a : NNReal × E | a.1 ≤ s}ᶜ = {a | s < a.1} := by
  ext a
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  exact not_le

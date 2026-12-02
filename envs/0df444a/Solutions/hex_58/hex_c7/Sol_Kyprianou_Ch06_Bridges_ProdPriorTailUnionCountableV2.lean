-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorTailUnionCountableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:50:00.972328+00:00
-- url     : https://prove2.me/submissions/804b8800-546b-4725-89cb-3ce677e9dee6

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) (A : Set (NNReal × E)) (hA : A.Countable) :
    ((A ∩ {a : NNReal × E | a.1 ≤ s}) ∪ (A ∩ {a : NNReal × E | s < a.1})).Countable := by
  exact (hA.mono Set.inter_subset_left).union (hA.mono Set.inter_subset_left)

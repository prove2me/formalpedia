-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdRestrictUnionDisjointV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:17:11.681651+00:00
-- url     : https://prove2.me/submissions/02c23cef-d22b-4ab1-a793-43a4512a87b4

import Mathlib
open MeasureTheory
set_option autoImplicit false
theorem solution (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E))
    (A B : Set (NNReal × E)) (hDisj : Disjoint A B) (hB : MeasurableSet B) :
    mu.restrict (A ∪ B) = mu.restrict A + mu.restrict B := by
  exact mu.restrict_union hDisj hB

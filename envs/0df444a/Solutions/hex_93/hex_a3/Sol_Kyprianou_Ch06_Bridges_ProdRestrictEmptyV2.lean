-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdRestrictEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:13:41.240058+00:00
-- url     : https://prove2.me/submissions/50d4ccbf-8a98-4e6d-a282-8ab629a26cd4

import Mathlib
open MeasureTheory
set_option autoImplicit false
theorem solution (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E)) :
    mu.restrict (∅ : Set (NNReal × E)) = 0 := by
  simp

-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.ProdRestrictEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:38.001571+00:00
-- url     : https://prove2.me/submissions/8a0e5fd2-7343-4888-965d-dfa352d40289

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory
set_option autoImplicit false
theorem solution
    (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E)) :
    mu.restrict (∅ : Set (NNReal × E)) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.ProdRestrictUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:27:13.850684+00:00
-- url     : https://prove2.me/submissions/3b4bfc48-d435-4395-8659-c5cf636a4462

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory
set_option autoImplicit false
theorem solution
    (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E)) :
    mu.restrict (Set.univ : Set (NNReal × E)) = mu := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailMapEmptyEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:32:08.958617+00:00
-- url     : https://prove2.me/submissions/f58be971-f97f-4911-a7d0-c0585460a02f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) ∅ = 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

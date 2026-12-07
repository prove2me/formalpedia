-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.priorMapEmptyEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:31:01.006416+00:00
-- url     : https://prove2.me/submissions/395e8537-198c-4415-9faf-7ce35f729ddd

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∅ = 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

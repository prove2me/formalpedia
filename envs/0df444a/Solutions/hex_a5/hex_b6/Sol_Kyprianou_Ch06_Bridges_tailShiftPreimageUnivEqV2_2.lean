-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailShiftPreimageUnivEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:39.345481+00:00
-- url     : https://prove2.me/submissions/3e5fa3ee-e7b2-4f0a-ab9a-e4a30202f9d5

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (Set.univ : Set (NNReal × ExcursionMarkV2)) = Set.univ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

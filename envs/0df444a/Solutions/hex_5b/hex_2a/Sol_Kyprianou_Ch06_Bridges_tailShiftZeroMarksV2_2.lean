-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailShiftZeroMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:51.605505+00:00
-- url     : https://prove2.me/submissions/d7ec4b9b-49fb-4302-8aa3-d542545de4fd

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (a : NNReal × ExcursionMarkV2) :
    (a.1 - 0, a.2) = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

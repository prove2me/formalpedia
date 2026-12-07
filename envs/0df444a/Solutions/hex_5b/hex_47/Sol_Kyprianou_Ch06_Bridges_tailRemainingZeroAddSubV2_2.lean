-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingZeroAddSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:53.586607+00:00
-- url     : https://prove2.me/submissions/b10533ba-649d-4def-8e9f-f20ca5f90ab6

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s : NNReal) :
    0 + (l.untopD 0 - s) = l.untopD 0 - s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

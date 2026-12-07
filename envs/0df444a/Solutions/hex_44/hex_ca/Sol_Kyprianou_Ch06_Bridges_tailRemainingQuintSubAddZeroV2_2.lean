-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingQuintSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:28:36.082731+00:00
-- url     : https://prove2.me/submissions/1b4c747f-0bdb-4023-81f2-36dc27822a4a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w : NNReal) :
    l.untopD 0 - s - t - u - v - w + 0 = l.untopD 0 - s - t - u - v - w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

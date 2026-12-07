-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingQuadSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:25:11.45585+00:00
-- url     : https://prove2.me/submissions/6c716942-8672-4327-b5b9-9584de807ecc

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v : NNReal) :
    l.untopD 0 - s - t - u - v + 0 = l.untopD 0 - s - t - u - v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

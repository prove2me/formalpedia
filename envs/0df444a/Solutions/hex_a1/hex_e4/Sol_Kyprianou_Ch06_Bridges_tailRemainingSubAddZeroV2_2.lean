-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:43.741689+00:00
-- url     : https://prove2.me/submissions/7c76b02a-1fe8-413f-9adf-08c62a20180b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s : NNReal) :
    l.untopD 0 - s - 0 = l.untopD 0 - s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingAddZeroRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:43.531952+00:00
-- url     : https://prove2.me/submissions/5dc2e783-ea36-4710-baf5-b4dcb12aefae

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s : NNReal) :
    l.untopD 0 - s + 0 = l.untopD 0 - s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

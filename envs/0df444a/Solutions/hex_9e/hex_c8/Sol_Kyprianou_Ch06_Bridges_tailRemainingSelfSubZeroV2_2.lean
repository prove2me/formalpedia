-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingSelfSubZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:17.14973+00:00
-- url     : https://prove2.me/submissions/79f33db4-7a45-406f-a5f9-6c73397a0e55

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s : NNReal) :
    l.untopD 0 - l.untopD 0 - s = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

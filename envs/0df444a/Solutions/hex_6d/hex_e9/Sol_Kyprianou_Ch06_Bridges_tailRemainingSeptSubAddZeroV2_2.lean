-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingSeptSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:34:27.982565+00:00
-- url     : https://prove2.me/submissions/6e0c8387-106e-433c-843a-050a0ac10de0

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y + 0 = l.untopD 0 - s - t - u - v - w - x - y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingOctSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:37:22.959341+00:00
-- url     : https://prove2.me/submissions/da4ec52b-9809-4a13-ba4f-63d00adbf3d1

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z + 0 = l.untopD 0 - s - t - u - v - w - x - y - z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

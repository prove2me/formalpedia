-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingZeroAddTripleSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:22:51.715405+00:00
-- url     : https://prove2.me/submissions/c71f7359-e7dc-4531-9c22-49f36d294f2d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u : NNReal) :
    0 + (l.untopD 0 - s - t - u) = l.untopD 0 - s - t - u := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

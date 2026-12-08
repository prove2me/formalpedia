-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.zeroLeNNRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:02:38.821152+00:00
-- url     : https://prove2.me/submissions/eed2342c-2873-456b-b6bf-12f028f0167b

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution
    (a : NNReal) : 0 ≤ a := by 
  first | exact le_rfl | exact bot_le | exact le_top

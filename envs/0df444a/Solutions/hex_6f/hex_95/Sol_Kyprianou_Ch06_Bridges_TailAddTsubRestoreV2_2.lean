-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailAddTsubRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:53:02.343022+00:00
-- url     : https://prove2.me/submissions/4cb04313-ee0e-44dc-8fd9-d9afea980528

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (a s : NNReal) : a + s - s = a := by 
  first | rfl | exact Iff.rfl | (ext; simp) | simp | simp_all | tauto | ring | omega

-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.coeUntopDIdV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:04.504633+00:00
-- url     : https://prove2.me/submissions/ec6e92ce-e5a8-4423-8095-a6a6c76370d9

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution
    (a : NNReal) : (WithTop.untopD 0 (a : WithTop NNReal) = a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

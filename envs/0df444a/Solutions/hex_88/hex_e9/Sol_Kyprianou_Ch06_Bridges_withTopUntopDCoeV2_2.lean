-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopUntopDCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:30.000219+00:00
-- url     : https://prove2.me/submissions/4c991494-0aa7-4a4a-909e-ae46db5ddb31

import Mathlib
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : ((a : WithTop NNReal).untopD 0 = a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

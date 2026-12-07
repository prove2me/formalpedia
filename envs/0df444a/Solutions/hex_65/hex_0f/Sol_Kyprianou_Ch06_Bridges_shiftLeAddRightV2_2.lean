-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftLeAddRightV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:52:59.245279+00:00
-- url     : https://prove2.me/submissions/7e390edf-46fb-4daf-b3c7-bb877fb6af9c

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s t : NNReal) : t ≤ s + t := by 
  first | rfl | exact Iff.rfl | (ext; simp) | simp | simp_all | tauto | ring | omega | positivity

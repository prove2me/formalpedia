-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:52:59.37077+00:00
-- url     : https://prove2.me/submissions/4c7fb3d5-ebe3-470d-aa21-6fef246df263

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s t : NNReal) : s ≤ s + t := by 
  first | rfl | exact Iff.rfl | (ext; simp) | simp | simp_all | tauto | ring | omega | positivity

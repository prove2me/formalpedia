-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.discountProdRangeZero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:23.751995+00:00
-- url     : https://prove2.me/submissions/cc5e7391-065b-47e7-8509-4cf64a284bfa

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false
theorem solution (f : Nat → Real) : ∏ i ∈ Finset.range 0, f i = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

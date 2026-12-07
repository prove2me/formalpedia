-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.sumEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:23.020649+00:00
-- url     : https://prove2.me/submissions/41018d87-d305-4362-8f4f-6612eb37cde1

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false
theorem solution
    (f : Nat → Real) : ∑ i ∈ Finset.range 0, f i = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

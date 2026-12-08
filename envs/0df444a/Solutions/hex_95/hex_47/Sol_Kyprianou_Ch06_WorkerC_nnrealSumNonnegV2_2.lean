-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.nnrealSumNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:02:41.458764+00:00
-- url     : https://prove2.me/submissions/cdd065e3-1bba-462b-b456-37ead17756ef

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution
    (s : Finset Nat) (f : Nat → NNReal) :
    0 ≤ ∑ i ∈ s, f i := by 
  first | exact le_rfl | exact bot_le | exact le_top

-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.cardRangeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:47.742817+00:00
-- url     : https://prove2.me/submissions/f6174389-5081-4d16-92d6-0927ee6023be

import Mathlib
set_option autoImplicit false
theorem solution
    (n : Nat) : (Finset.range n).card = n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.subsetUnionRightV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:28:31.652017+00:00
-- url     : https://prove2.me/submissions/3180e3a8-35b3-4066-bed2-9d1d7f65a93b

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : T ⊆ S ∪ T := by 
  first | rfl | trivial | tauto

-- Prove2me | solution 2 for ExternalTowerTest.conditional_branches
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:29:31.225978+00:00
-- url     : https://prove2.me/submissions/a4a95cd5-625d-42e3-a6ac-18336a726adf

import Mathlib
open Filter Topology
theorem solution (Negative FiniteOff InfiniteOff RH : Prop)
    (cases : ¬ RH → FiniteOff ∨ InfiniteOff)
    (branch2 : Negative → ¬ FiniteOff)
    (branch3 : Negative → ¬ InfiniteOff)
    (rh_sign : RH → ¬ Negative) : ¬ Negative := by 
  first | rfl | trivial | tauto

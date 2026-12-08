-- Prove2me | solution 3 for ExternalTowerTest.conditional_branches
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:13:04.456606+00:00
-- url     : https://prove2.me/submissions/9bd66ef7-1980-4583-acf7-bce567c83cae

import Mathlib
open Filter Topology
theorem solution (Negative FiniteOff InfiniteOff RH : Prop)
    (cases : ¬ RH → FiniteOff ∨ InfiniteOff)
    (branch2 : Negative → ¬ FiniteOff)
    (branch3 : Negative → ¬ InfiniteOff)
    (rh_sign : RH → ¬ Negative) : ¬ Negative := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop

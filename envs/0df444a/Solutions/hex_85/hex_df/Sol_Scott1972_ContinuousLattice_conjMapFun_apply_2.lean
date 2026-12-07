-- Prove2me | solution 2 for Scott1972.ContinuousLattice.conjMapFun_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:01.779317+00:00
-- url     : https://prove2.me/submissions/97c5ecbd-d0c2-4665-b9bc-a5450bc5bba1

import Definitions.hex_7d.hex_fa.Def_Scott1972_ContinuousLattice_InverseLimits
import Mathlib.Order.Hom.Basic
import Mathlib.Topology.Homeomorph.Defs
import Definitions.hex_97.hex_12.Def_Scott1972_ContinuousLattice_FunctionSpaceTower
set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
universe u
attribute [instance] CLat.str
open Set
variable {Y Z W : Type u} [CompleteLattice Y] [CompleteLattice Z] [CompleteLattice W]
theorem solution (post : ScottMap Y Z) (pre : ScottMap W Y) (f : ScottMap Y Y) (x : W) :
    conjMapFun post pre f x = post (f (pre x)) := by 
  rfl

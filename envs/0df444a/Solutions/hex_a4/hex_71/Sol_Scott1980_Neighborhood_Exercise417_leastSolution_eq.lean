-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise417.leastSolution_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:14:49.087489+00:00
-- url     : https://prove2.me/submissions/27bdb8b3-8ea1-4fde-82d2-d48aabf3d98d

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Definitions.hex_85.hex_e6.Def_Scott1980_Neighborhood_Exercise417
import Theorems.hex_8b.hex_36.Thm_Scott1980_Neighborhood_Exercise417_F_monotone
import Theorems.hex_2e.hex_38.Thm_Scott1980_Neighborhood_Exercise414_lfpSet_isFixed


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise417
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise417
theorem _root_.solution (a b : S) :
    F a b (lfpSet (F a b)) = lfpSet (F a b) :=
  lfpSet_isFixed (F a b) (F_monotone a b)
end Scott1980.Neighborhood.Exercise417

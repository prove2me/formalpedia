-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise417.a_mem_F
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:34.619389+00:00
-- url     : https://prove2.me/submissions/ae63ad1d-fcf0-4760-9dd5-1482dcd5defc

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Definitions.hex_85.hex_e6.Def_Scott1980_Neighborhood_Exercise417

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise417
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise417
theorem _root_.solution (a b : S) (x : Set S) : a ∈ F a b x :=
  base_subset_F a b x (Set.mem_union_right _ (Set.mem_insert _ _))
end Scott1980.Neighborhood.Exercise417

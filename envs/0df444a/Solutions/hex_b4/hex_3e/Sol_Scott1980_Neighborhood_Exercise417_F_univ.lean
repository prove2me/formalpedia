-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise417.F_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:51:07.413672+00:00
-- url     : https://prove2.me/submissions/e6a17314-18c1-476a-98cd-766a8a513946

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
theorem _root_.solution (a b : S) : F a b (Set.univ : Set S) = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro s _
  exact self_mul_subset_F a b _ (Set.mem_mul.mpr ⟨1, trivial, s, trivial, one_mul s⟩)
end Scott1980.Neighborhood.Exercise417

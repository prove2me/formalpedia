-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise515.kpow_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:20:11.575126+00:00
-- url     : https://prove2.me/submissions/b364f310-9968-41f7-b47d-5a83dfea6164

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise515
theorem _root_.solution (z : Set S) (n : ℕ) : kpow z (n + 1) = z * kpow z n := rfl
end Scott1980.Neighborhood.Exercise515

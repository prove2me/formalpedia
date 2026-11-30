-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise515.mem_star
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:42:57.897476+00:00
-- url     : https://prove2.me/submissions/d55970a3-fcda-4d31-9b3d-a76eb72ebb26

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem solution {z : Set S} {s : S} : s ∈ star z ↔ ∃ n, s ∈ kpow z n := by
  exact Iff.rfl


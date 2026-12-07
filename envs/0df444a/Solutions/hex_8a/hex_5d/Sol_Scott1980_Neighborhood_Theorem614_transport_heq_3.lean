-- Prove2me | solution 3 for Scott1980.Neighborhood.Theorem614.transport_heq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:28:31.997787+00:00
-- url     : https://prove2.me/submissions/2303f2bd-2aff-488d-80ec-6c206b271a56

import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_66.hex_a0.Def_Scott1980_Neighborhood_Theorem614
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w
open Scott1980.Neighborhood.Theorem614
variable {α : Type w}
theorem solution {Obj : Type*} [Category Obj] {X Y : Obj} (e : X = Y)
    (f : Category.Hom X X) : HEq (e ▸ f : Category.Hom Y Y) f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

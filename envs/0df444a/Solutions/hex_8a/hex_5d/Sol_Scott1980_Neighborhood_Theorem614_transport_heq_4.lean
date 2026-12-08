-- Prove2me | solution 4 for Scott1980.Neighborhood.Theorem614.transport_heq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:24:02.029348+00:00
-- url     : https://prove2.me/submissions/f6916015-11e2-42cf-9a75-ff6e42cd60ab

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Category.Hom; first | rfl | ring | abel | norm_num | simp_all | grind)

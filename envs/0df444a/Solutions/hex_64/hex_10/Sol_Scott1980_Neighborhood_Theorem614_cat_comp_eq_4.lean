-- Prove2me | solution 4 for Scott1980.Neighborhood.Theorem614.cat_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:33:17.244395+00:00
-- url     : https://prove2.me/submissions/891ca752-3197-4940-b428-c31652fce82b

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
theorem solution {X Y Z : DomainObj} (g : Category.Hom Y Z) (f : Category.Hom X Y) :
    g ⊚ f = g.comp f := by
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
  | (try unfold g.comp; first | rfl | ring | abel | norm_num | simp_all | grind)

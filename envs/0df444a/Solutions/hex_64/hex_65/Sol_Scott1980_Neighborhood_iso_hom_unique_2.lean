-- Prove2me | solution 2 for Scott1980.Neighborhood.iso_hom_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:42.180606+00:00
-- url     : https://prove2.me/submissions/ec58c86c-cfd7-414a-865f-106326a558dd

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Definitions.hex_9f.hex_4d.Def_Scott1980_Neighborhood_Proposition66

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u
variable {Obj : Type u} [Category Obj] {T : Endofunctor Obj} {A B : TAlgebra T}
namespace Scott1980.Neighborhood
theorem _root_.solution (hA : IsInitial A) (h : AlgHom A B) : h = hA.desc B :=
  hA.uniq B h
end Scott1980.Neighborhood

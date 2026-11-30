-- Prove2me | solution 1 for Scott1980.Neighborhood.toElementMap_sectionMap_principal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:21:51.37633+00:00
-- url     : https://prove2.me/submissions/d560b416-a156-43a0-8567-050b2b8a392e

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Theorems.hex_93.hex_81.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_ofMono_principal
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E}
variable {β : Type u} {F : NeighborhoodSystem β} (e : FixSet a ≃o F.Element)
namespace Scott1980.Neighborhood
theorem _root_.solution {X : Set β} (hX : F.mem X) :
    (sectionMap e).toElementMap (F.principal hX) = (e.symm (F.principal hX)).1 :=
  toElementMap_ofMono_principal _ _ X hX
end Scott1980.Neighborhood

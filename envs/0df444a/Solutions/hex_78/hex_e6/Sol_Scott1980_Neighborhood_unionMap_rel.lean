-- Prove2me | solution 1 for Scott1980.Neighborhood.unionMap_rel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:51.025913+00:00
-- url     : https://prove2.me/submissions/71e1c261-6ee2-441a-a28d-24867662b965

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_f9.hex_cf.Def_Scott1980_Neighborhood_Exercise720

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution {V : NeighborhoodSystem α} {A : Set (Set (Set α))} {B : Set (Set α)} :
    (unionMap V).rel A B ↔ V.PowerDomain.PDmem A ∧ V.PDmem B ∧ ∀ S ∈ A, ∀ X ∈ S, ∃ Y ∈ B, X ⊆ Y :=
  Iff.rfl
end Scott1980.Neighborhood

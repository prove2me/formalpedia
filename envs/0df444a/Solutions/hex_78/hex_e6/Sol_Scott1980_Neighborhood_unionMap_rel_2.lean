-- Prove2me | solution 2 for Scott1980.Neighborhood.unionMap_rel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:44:59.785636+00:00
-- url     : https://prove2.me/submissions/40c1d6c7-5995-4ab4-b5ca-52e477fe04da

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_f9.hex_cf.Def_Scott1980_Neighborhood_Exercise720
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*}
theorem solution {V : NeighborhoodSystem α} {A : Set (Set (Set α))} {B : Set (Set α)} :
    (unionMap V).rel A B ↔ V.PowerDomain.PDmem A ∧ V.PDmem B ∧ ∀ S ∈ A, ∀ X ∈ S, ∃ Y ∈ B, X ⊆ Y := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

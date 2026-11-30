-- Prove2me | solution 1 for Scott1980.Neighborhood.trianglelefteq_funSpace_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:55.680134+00:00
-- url     : https://prove2.me/submissions/62f849ec-8d96-4cc3-a2e8-1682fa68a7f3

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_78.hex_ca.Thm_Scott1980_Neighborhood_evalBotMap_comp_constFunMap
import Theorems.hex_b0.hex_67.Thm_Scott1980_Neighborhood_constFunMap_comp_evalBotMap_le
import Theorems.hex_4d.hex_5d.Thm_Scott1980_Neighborhood_trianglelefteq_of_projectionPair


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)
namespace Scott1980.Neighborhood
theorem _root_.solution : B ⊴ funSpace A B :=
  trianglelefteq_of_projectionPair (constFunMap A B) (evalBotMap A B)
    (evalBotMap_comp_constFunMap A B) (constFunMap_comp_evalBotMap_le A B)
end Scott1980.Neighborhood

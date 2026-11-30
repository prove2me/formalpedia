-- Prove2me | solution 2 for Scott1980.Neighborhood.trianglelefteq_prod_snd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:05:36.723975+00:00
-- url     : https://prove2.me/submissions/6e754458-4187-439f-b3bd-8b276cfe2a38

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_60.hex_84.Thm_P2M_Scott1980_Neighborhood_proj__comp_embedSnd_21365e718230
import Theorems.hex_f1.hex_ac.Thm_P2M_Scott1980_Neighborhood_embedSnd_comp_proj__le_033e132be8e1
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_4d.hex_5d.Thm_Scott1980_Neighborhood_trianglelefteq_of_projectionPair


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)
namespace Scott1980.Neighborhood
theorem _root_.solution : B ⊴ prod A B :=
  trianglelefteq_of_projectionPair (embedSnd A B) (proj₁ A B) (proj₁_comp_embedSnd A B)
    (embedSnd_comp_proj₁_le A B)
end Scott1980.Neighborhood

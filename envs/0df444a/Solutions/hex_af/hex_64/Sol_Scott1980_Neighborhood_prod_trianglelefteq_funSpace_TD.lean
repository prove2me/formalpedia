-- Prove2me | solution 1 for Scott1980.Neighborhood.prod_trianglelefteq_funSpace_TD
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:11:50.362421+00:00
-- url     : https://prove2.me/submissions/3a54f410-66f6-4ae7-a270-be626a570635

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
import Theorems.hex_68.hex_e5.Thm_Scott1980_Neighborhood_funToPair_comp_pairToFun
import Theorems.hex_cd.hex_6e.Thm_Scott1980_Neighborhood_pairToFun_comp_funToPair_le
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_4d.hex_5d.Thm_Scott1980_Neighborhood_trianglelefteq_of_projectionPair


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution : prod E E ⊴ funSpace TD E :=
  trianglelefteq_of_projectionPair pairToFun funToPair funToPair_comp_pairToFun
    pairToFun_comp_funToPair_le
end Scott1980.Neighborhood

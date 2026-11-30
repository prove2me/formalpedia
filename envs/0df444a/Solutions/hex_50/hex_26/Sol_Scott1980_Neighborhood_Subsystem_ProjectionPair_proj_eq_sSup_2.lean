-- Prove2me | solution 2 for Scott1980.Neighborhood.Subsystem.ProjectionPair.proj_eq_sSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:46:45.857061+00:00
-- url     : https://prove2.me/submissions/f750d24f-c202-4fe2-960b-37a9d4969460

import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_51.hex_ea.Def_Scott1980_Neighborhood_Exercise625
import Theorems.hex_c6.hex_bf.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_sSup
import Theorems.hex_5d.hex_08.Thm_Scott1980_Neighborhood_NeighborhoodSystem_sSup_le


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem Scott1980.Neighborhood.Subsystem.ProjectionPair
namespace Scott1980.Neighborhood.Subsystem.ProjectionPair
theorem _root_.solution (P : ProjectionPair D E) (y : E.Element) :
    P.proj.toElementMap y = D.sSup (P.lowerSet y) (P.lowerSet_bounded y) := by
  apply le_antisymm
  · exact D.le_sSup _ (P.lowerSet_bounded y) (P.inj_proj_apply_le y)
  · exact D.sSup_le _ (P.lowerSet_bounded y) fun x hx => (P.galois x y).mp hx
end Scott1980.Neighborhood.Subsystem.ProjectionPair

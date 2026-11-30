-- Prove2me | solution 2 for Scott1980.Neighborhood.Subsystem.ProjectionPair.inj_eq_sInf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:46:56.861311+00:00
-- url     : https://prove2.me/submissions/c526c398-7035-4e9e-978b-54b5a78094d3

import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_51.hex_ea.Def_Scott1980_Neighborhood_Exercise625
import Theorems.hex_e0.hex_59.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_sInf
import Theorems.hex_57.hex_c3.Thm_Scott1980_Neighborhood_NeighborhoodSystem_sInf_le


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem Scott1980.Neighborhood.Subsystem.ProjectionPair
namespace Scott1980.Neighborhood.Subsystem.ProjectionPair
theorem _root_.solution (P : ProjectionPair D E) (x : D.Element) :
    P.inj.toElementMap x = E.sInf (P.upperSet x) (P.upperSet_nonempty x) := by
  apply le_antisymm
  · exact E.le_sInf _ (P.upperSet_nonempty x) _ fun y hy => (P.galois x y).mpr hy
  · refine E.sInf_le _ (P.upperSet_nonempty x) ?_
    rw [mem_upperSet, P.proj_inj_apply x]
end Scott1980.Neighborhood.Subsystem.ProjectionPair

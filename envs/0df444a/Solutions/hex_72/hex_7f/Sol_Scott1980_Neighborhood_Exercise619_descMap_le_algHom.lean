-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.descMap_le_algHom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:45:57.950313+00:00
-- url     : https://prove2.me/submissions/2ff27ed9-ebd2-443e-a3ea-a52a031c08d3

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_dd.hex_4c.Def_Scott1980_Neighborhood_Exercise623
import Theorems.hex_3c.hex_5e.Thm_Scott1980_Neighborhood_Exercise619_descRel_le_algHom

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {N : ScottSys} (hN : ([] : Str) ∈ N.sys.master) (B : TAlgebra (TexpF N))
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution (g : AlgHom (ExpAlg N hN) B) : descMap hN B ≤ g.hom.1 := by
  intro X Y hr
  obtain ⟨n, hn⟩ := hr
  exact descRel_le_algHom hN B g n X Y hn
end Scott1980.Neighborhood.Exercise619

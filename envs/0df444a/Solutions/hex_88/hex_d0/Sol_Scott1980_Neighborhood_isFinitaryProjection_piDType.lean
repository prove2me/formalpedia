-- Prove2me | solution 1 for Scott1980.Neighborhood.isFinitaryProjection_piDType
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:22:58.501125+00:00
-- url     : https://prove2.me/submissions/93b32639-5f89-41b9-8653-86d3a6a58551

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_d5.hex_82.Thm_Scott1980_Neighborhood_isFinitaryProjection_decode_subU
import Theorems.hex_39.hex_60.Thm_Scott1980_Neighborhood_toElementMap_piDTypeMap

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (d : ApproximableMap U U) (s : U.Element) :
    IsFinitaryProjection (piDType d s) := by
  unfold piDType
  rw [toElementMap_piDTypeMap]
  exact isFinitaryProjection_decode_subU (d.toElementMap s)
end Scott1980.Neighborhood

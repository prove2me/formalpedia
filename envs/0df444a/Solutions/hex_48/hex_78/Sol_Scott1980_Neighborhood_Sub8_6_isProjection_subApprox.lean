-- Prove2me | solution 1 for Scott1980.Neighborhood.Sub8_6.isProjection_subApprox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:44:01.898131+00:00
-- url     : https://prove2.me/submissions/89aa9e42-9485-4f61-9f36-4fca2ff472f1

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Theorems.hex_25.hex_eb.Thm_Scott1980_Neighborhood_Sub8_6_isRetraction_subApprox
import Theorems.hex_cb.hex_72.Thm_Scott1980_Neighborhood_Sub8_6_subApprox_le_idMap

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Sub8_6
namespace Scott1980.Neighborhood.Sub8_6
theorem _root_.solution : IsProjection (subApprox (E := E)) :=
  ⟨isRetraction_subApprox, subApprox_le_idMap⟩
end Scott1980.Neighborhood.Sub8_6

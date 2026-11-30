-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.PDmem_master
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:34.900599+00:00
-- url     : https://prove2.me/submissions/46c42a9a-2e6e-47a6-8ede-df50ce021f1a

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_12.hex_e6.Def_Scott1980_Neighborhood_Exercise120
import Mathlib.Tactic
import Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79
import Theorems.hex_7d.hex_a8.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_upSet

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution : V.PDmem (V.upSet V.master) := V.PDmem_upSet V.master_mem
end Scott1980.Neighborhood.NeighborhoodSystem

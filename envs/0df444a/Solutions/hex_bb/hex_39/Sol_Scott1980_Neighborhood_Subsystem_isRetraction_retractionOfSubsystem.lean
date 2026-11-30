-- Prove2me | solution 1 for Scott1980.Neighborhood.Subsystem.isRetraction_retractionOfSubsystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:47:37.838194+00:00
-- url     : https://prove2.me/submissions/454f6690-2fd6-4546-9985-90b23d66b90b

import Definitions.hex_74.hex_79.Def_Scott1980_Neighborhood_Definition81
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
import Theorems.hex_43.hex_c8.Thm_Scott1980_Neighborhood_ApproximableMap_comp_assoc
import Theorems.hex_a3.hex_14.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_comp


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem
namespace Scott1980.Neighborhood.Subsystem
theorem _root_.solution (h : D ◁ E) :
    IsRetraction (retractionOfSubsystem h) := by
  show (h.inj.comp h.proj).comp (h.inj.comp h.proj) = h.inj.comp h.proj
  rw [comp_assoc, ← comp_assoc h.proj h.inj h.proj, h.proj_comp_inj, idMap_comp]
end Scott1980.Neighborhood.Subsystem

-- Prove2me | solution 2 for Scott1980.Neighborhood.Subsystem.isFinitary_retractionOfSubsystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:31.036922+00:00
-- url     : https://prove2.me/submissions/762f67b6-74b2-4acc-9c1a-71d9d6502568

import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem
variable {h : D ◁ E}
namespace Scott1980.Neighborhood.Subsystem
theorem _root_.solution (h : D ◁ E) :
    IsFinitary (retractionOfSubsystem h) :=
  ⟨α, D, ⟨(elementIso h).symm⟩⟩
end Scott1980.Neighborhood.Subsystem

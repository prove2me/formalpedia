-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.mem_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:20:31.876187+00:00
-- url     : https://prove2.me/submissions/88e0b118-3c08-40f5-a7de-283c6097c1db

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution {X : Set α} {x : V.Element} :
    x ∈ V.basicOpen X ↔ x.mem X := Iff.rfl
end Scott1980.Neighborhood.NeighborhoodSystem

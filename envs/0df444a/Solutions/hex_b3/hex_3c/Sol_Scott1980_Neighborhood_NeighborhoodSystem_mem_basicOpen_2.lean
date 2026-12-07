-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.mem_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:50.894496+00:00
-- url     : https://prove2.me/submissions/ab26cbf8-33a5-4cde-92a9-0fc0d4965367

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
theorem solution {X : Set α} {x : V.Element} :
    x ∈ V.basicOpen X ↔ x.mem X := by 
  exact Iff.rfl

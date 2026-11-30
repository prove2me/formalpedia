-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.isOpen_iff_isOpenFilter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:07:04.960958+00:00
-- url     : https://prove2.me/submissions/d460c78d-b5de-4169-8e00-ded0092c2b90

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (U : Set V.Element) : IsOpen U ↔ V.IsOpenFilter U := Iff.rfl
end Scott1980.Neighborhood.NeighborhoodSystem

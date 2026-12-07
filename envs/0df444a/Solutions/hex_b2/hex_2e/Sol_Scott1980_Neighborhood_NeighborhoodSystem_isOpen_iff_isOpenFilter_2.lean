-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.isOpen_iff_isOpenFilter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:00.595794+00:00
-- url     : https://prove2.me/submissions/a3de9c38-8167-43c1-b747-730bb3431d12

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
theorem solution (U : Set V.Element) : IsOpen U ↔ V.IsOpenFilter U := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.isOpen_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:18:01.285656+00:00
-- url     : https://prove2.me/submissions/7eeeaaa4-ec67-4e14-b3a6-18c5972bd261

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem solution (X : Set α) : IsOpen (V.basicOpen X) := by
  show V.IsOpenFilter (V.basicOpen X)
  intro x hx
  exact ⟨X, hx, subset_rfl⟩


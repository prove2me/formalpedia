-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.optimalFix_le_sInf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:12:10.968275+00:00
-- url     : https://prove2.me/submissions/363f4f94-d891-4b5d-a3dd-5d0ec61a9c72

import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
import Definitions.hex_8d.hex_b7.Def_Scott1980_Neighborhood_Exercise416
import Theorems.hex_41.hex_1e.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_le


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (f : V.Element → V.Element) (hf : Monotone f) (S : Set V.Element)
    (hS : S.Nonempty) (hfix : ∀ s ∈ S, f s = s) :
    optimalFix f hf S hS hfix ≤ V.sInf S hS :=
  monoFix_le f _
end Scott1980.Neighborhood.NeighborhoodSystem

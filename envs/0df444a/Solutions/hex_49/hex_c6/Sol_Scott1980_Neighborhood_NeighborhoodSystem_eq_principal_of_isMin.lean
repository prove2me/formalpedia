-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.eq_principal_of_isMin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:49:35.487157+00:00
-- url     : https://prove2.me/submissions/2168580b-518a-4f5b-9fdb-a3acf2444dca

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (x : V.Element) {X : Set α} (hX : x.mem X)
    (hmin : ∀ Y, x.mem Y → X ⊆ Y) : x = V.principal (x.sub hX) := by
  apply Element.ext
  intro Z
  constructor
  · intro hZ
    exact ⟨x.sub hZ, hmin Z hZ⟩
  · rintro ⟨hZmem, hXZ⟩
    exact x.up_mem hX hZmem hXZ
end Scott1980.Neighborhood.NeighborhoodSystem

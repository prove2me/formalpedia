-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.Element.mem_interUpTo_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:47.676713+00:00
-- url     : https://prove2.me/submissions/43506e58-974d-418f-9859-c3e8e4ecdb4c

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Theorems.hex_cc.hex_34.Thm_Scott1980_Neighborhood_NeighborhoodSystem_interUpTo_subset
import Theorems.hex_97.hex_0a.Thm_Scott1980_Neighborhood_NeighborhoodSystem_Element_mem_interUpTo

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
namespace Element
theorem _root_.solution {α : Type*} {V : NeighborhoodSystem α} (x : V.Element)
    (X : ℕ → Set α) {n : ℕ} (hX : ∀ i, i < n → V.mem (X i)) :
    x.mem (V.interUpTo X n) ↔ ∀ i, i < n → x.mem (X i) := by
  constructor
  · intro h i hi
    exact x.up_mem h (hX i hi) (V.interUpTo_subset X hi)
  · exact x.mem_interUpTo X
end Element
end Scott1980.Neighborhood.NeighborhoodSystem

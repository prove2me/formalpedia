-- Prove2me | solution 1 for Scott1980.Neighborhood.Example12.neighborhoodSystem.bot_lt_elemZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:40:04.41965+00:00
-- url     : https://prove2.me/submissions/81ff8cf1-480f-4e75-92fe-a65571f17031

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


section
set_option autoImplicit true
namespace Scott1980.Neighborhood.Example12
private theorem zero_ne_master : zero ≠ master := by
  intro h
  have : (1 : Token) ∈ zero := h ▸ (by simp [master])
  simp [zero] at this
namespace neighborhoodSystem
open NeighborhoodSystem
end neighborhoodSystem
end Scott1980.Neighborhood.Example12
end

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example12
open Scott1980.Neighborhood.Example12.neighborhoodSystem
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example12.neighborhoodSystem
theorem _root_.solution : bot < elemZero := by
  constructor
  · intro X hx; exact Or.inl hx
  · intro h
    have : bot.mem zero := h zero (Or.inr rfl)
    have hm : zero = master := this
    exact zero_ne_master hm
end Scott1980.Neighborhood.Example12.neighborhoodSystem

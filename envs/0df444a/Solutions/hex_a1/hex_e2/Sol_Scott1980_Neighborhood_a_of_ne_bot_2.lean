-- Prove2me | solution 2 for Scott1980.Neighborhood.a_of_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:14.041432+00:00
-- url     : https://prove2.me/submissions/c6a62d4c-e961-4dce-82ce-18ef29dfa65a

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α : Type*} {D : NeighborhoodSystem α}
variable (u : D.Element) (hu : u ≠ D.bot)
namespace Scott1980.Neighborhood
theorem _root_.solution {x : D.Element} (hx : x ≠ D.bot) : (a u).toElementMap x = u := by
  apply Element.ext
  intro Z
  rw [mem_toElementMap_a]
  constructor
  · rintro ⟨-, hZeq | ⟨-, huZ⟩⟩
    · exact hZeq ▸ u.master_mem
    · exact huZ
  · intro huZ
    exact ⟨u.sub huZ, Or.inr ⟨hx, huZ⟩⟩
end Scott1980.Neighborhood

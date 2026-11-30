-- Prove2me | solution 1 for Scott1980.Neighborhood.hii_piD
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:25:49.532435+00:00
-- url     : https://prove2.me/submissions/87cc0a33-92a7-43c0-a598-9827b8081a4f

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_99.hex_2f.Thm_Scott1980_Neighborhood_piD_toElementMap_mem_iff
import Theorems.hex_83.hex_ce.Thm_Scott1980_Neighborhood_hii_easy_direction
import Theorems.hex_fa.hex_c6.Thm_Scott1980_Neighborhood_hii_hard_direction

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (d : ApproximableMap U U) (x : (funSpace U U).Element)
    {Y : Set (ApproximableMap U U)} :
    ((piD d).toElementMap x).mem Y ↔
      (funSpace U U).mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y ∧ (piD d).rel X X := by
  rw [piD_toElementMap_mem_iff]
  constructor
  · rintro ⟨hYE, hmem⟩
    exact ⟨hYE, hii_hard_direction d x hYE hmem⟩
  · rintro ⟨hYE, X, hXx, hXY, hXX⟩
    have := hii_easy_direction d x hYE hXx hXY hXX
    rwa [piD_toElementMap_mem_iff] at this
end Scott1980.Neighborhood

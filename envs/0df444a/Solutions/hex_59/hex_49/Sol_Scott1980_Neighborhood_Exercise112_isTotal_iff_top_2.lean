-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise112.isTotal_iff_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:28:48.150648+00:00
-- url     : https://prove2.me/submissions/c80ab6f0-ff27-4692-869f-c1a0847f6bef

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112
import Theorems.hex_c2.hex_d7.Thm_Scott1980_Neighborhood_Exercise112_le_top
import Theorems.hex_d2.hex_7f.Thm_Scott1980_Neighborhood_Exercise112_top_isTotal

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise112
theorem _root_.solution (x : neighborhoodSystem.Element) :
    neighborhoodSystem.IsTotal x ↔ x = top := by
  constructor
  · intro h
    exact le_antisymm (le_top x) (h top (le_top x))
  · rintro rfl; exact top_isTotal
end Scott1980.Neighborhood.Exercise112

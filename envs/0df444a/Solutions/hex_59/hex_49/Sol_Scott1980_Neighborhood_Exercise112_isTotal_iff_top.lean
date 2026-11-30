-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise112.isTotal_iff_top
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T15:05:36.290142+00:00
-- url     : https://prove2.me/submissions/b7b55ca8-aec8-4845-abfb-9cf93957f7fb

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112
import Theorems.hex_d2.hex_7f.Thm_Scott1980_Neighborhood_Exercise112_top_isTotal
import Theorems.hex_c2.hex_d7.Thm_Scott1980_Neighborhood_Exercise112_le_top

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem
theorem _root_.solution (x : neighborhoodSystem.Element) :
    neighborhoodSystem.IsTotal x ↔ x = top := by
  first
  | exact (
      by
        constructor
        · intro h
          exact le_antisymm (Scott1980.Neighborhood.Exercise112.le_top x) (h top (Scott1980.Neighborhood.Exercise112.le_top x))
        · rintro rfl; exact top_isTotal
    )
  | rfl
  | (simp_all; done)


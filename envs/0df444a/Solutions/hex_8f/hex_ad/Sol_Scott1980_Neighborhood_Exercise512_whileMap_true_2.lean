-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise512.whileMap_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:59.604134+00:00
-- url     : https://prove2.me/submissions/5c2c7547-de79-45dc-b4e4-ad694ae1ba28

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_13.hex_d5.Def_Scott1980_Neighborhood_Exercise512
import Theorems.hex_b5.hex_55.Thm_Scott1980_Neighborhood_Exercise512_whileMap_rec
import Theorems.hex_24.hex_99.Thm_Scott1980_Neighborhood_Exercise326_cond_true


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise512
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Exercise326 (cond TD)
variable {α : Type*} (V : NeighborhoodSystem α)
  (p : ApproximableMap V TD) (f : ApproximableMap V V)
namespace Scott1980.Neighborhood.Exercise512
theorem _root_.solution {x : V.Element} (hx : p.toElementMap x = Example23.trueElt) :
    (whileMap V p f).toElementMap x = (whileMap V p f).toElementMap (f.toElementMap x) := by
  rw [whileMap_rec, hx, Exercise326.cond_true]
end Scott1980.Neighborhood.Exercise512

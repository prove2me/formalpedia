-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise512.Wop_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:33:02.792129+00:00
-- url     : https://prove2.me/submissions/54363d62-bcd5-4c99-b0df-45f069cbdacf

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_13.hex_d5.Def_Scott1980_Neighborhood_Exercise512
import Theorems.hex_ec.hex_a2.Thm_Scott1980_Neighborhood_Exercise512_bodyMap_apply
import Theorems.hex_e3.hex_ca.Thm_Scott1980_Neighborhood_toElementMap_curry_apply


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise512
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Exercise326 (cond TD)
variable {α : Type*} (V : NeighborhoodSystem α)
  (p : ApproximableMap V TD) (f : ApproximableMap V V)
namespace Scott1980.Neighborhood.Exercise512
theorem _root_.solution (w : (funSpace V V).Element) (x : V.Element) :
    (toApproxMap ((Wop V p f).toElementMap w)).toElementMap x =
      (cond V).toElementMap
        (pair (p.toElementMap x)
          (pair ((toApproxMap w).toElementMap (f.toElementMap x)) x)) := by
  rw [Wop, toElementMap_curry_apply, bodyMap_apply]
end Scott1980.Neighborhood.Exercise512

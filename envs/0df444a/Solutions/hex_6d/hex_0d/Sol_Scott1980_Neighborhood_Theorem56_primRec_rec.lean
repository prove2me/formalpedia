-- Prove2me | solution 1 for Scott1980.Neighborhood.Theorem56.primRec_rec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:57:51.972132+00:00
-- url     : https://prove2.me/submissions/58b7b2f6-cd53-4786-a2bb-2dde3e08faf7

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_86.hex_da.Def_Scott1980_Neighborhood_Theorem56
import Theorems.hex_3b.hex_9a.Thm_Scott1980_Neighborhood_Theorem56_primBody_apply
import Theorems.hex_6e.hex_51.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_fixElement
import Theorems.hex_05.hex_b6.Thm_Scott1980_Neighborhood_Example43_constLiftN_natElem
import Theorems.hex_b8.hex_2d.Thm_Scott1980_Neighborhood_Example43_predMap_bot
import Theorems.hex_cf.hex_38.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_succ
import Theorems.hex_98.hex_0a.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_zero
import Theorems.hex_ca.hex_85.Thm_Scott1980_Neighborhood_Example43_succMap_bot
import Theorems.hex_0e.hex_7e.Thm_Scott1980_Neighborhood_Example43_succMap_natElem
import Theorems.hex_ec.hex_79.Thm_Scott1980_Neighborhood_Example43_zeroMap_bot
import Theorems.hex_60.hex_4b.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_succ
import Theorems.hex_9c.hex_6c.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_zero
import Theorems.hex_e3.hex_ca.Thm_Scott1980_Neighborhood_toElementMap_curry_apply


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Theorem56
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Example43 (N natElem zeroElt succMap predMap zeroMap
  succMap_natElem succMap_bot predMap_natElem_succ predMap_natElem_zero predMap_bot
  zeroMap_natElem_zero zeroMap_natElem_succ zeroMap_bot constLiftN constLiftN_natElem)
open Scott1980.Neighborhood.Exercise326 (cond)
variable (f : ApproximableMap N N) (g : ApproximableMap (prod N (prod N N)) N)
namespace Scott1980.Neighborhood.Theorem56
theorem _root_.solution (x y : N.Element) :
    (primRec f g).toElementMap (pair x y) =
      (cond N).toElementMap
        (pair (zeroMap.toElementMap x)
          (pair (f.toElementMap y)
            (g.toElementMap
              (pair (predMap.toElementMap x)
                (pair y ((primRec f g).toElementMap
                  (pair (predMap.toElementMap x) y))))))) := by
  have hfix : (primOp f g).toElementMap (primOp f g).fixElement = (primOp f g).fixElement :=
    toElementMap_fixElement (primOp f g)
  have hval := toElementMap_curry_apply (primBody f g) (primOp f g).fixElement (pair x y)
  rw [← primOp, hfix] at hval
  rw [primRec, hval, primBody_apply]
end Scott1980.Neighborhood.Theorem56

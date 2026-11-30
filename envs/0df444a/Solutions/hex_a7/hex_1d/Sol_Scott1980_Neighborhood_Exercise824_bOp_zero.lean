-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise824.bOp_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:27:02.357933+00:00
-- url     : https://prove2.me/submissions/fdb143a0-0841-43fb-ad88-93054785819a

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
import Theorems.hex_04.hex_91.Thm_Scott1980_Neighborhood_Exercise824_pairSpace_bot_snd
import Theorems.hex_49.hex_ef.Thm_Scott1980_Neighborhood_Exercise824_iterElem_zero_pair
import Theorems.hex_b5.hex_8c.Thm_Scott1980_Neighborhood_Exercise823_toApproxMap_bot_eq_constMap


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise824
theorem _root_.solution (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) :
    bOp s t 0 = constMap E E.bot := by
  show toApproxMap ((paired s t).iterElem 0).snd = constMap E E.bot
  rw [iterElem_zero_pair, pairSpace_bot_snd, Exercise823.toApproxMap_bot_eq_constMap]
end Scott1980.Neighborhood.Exercise824

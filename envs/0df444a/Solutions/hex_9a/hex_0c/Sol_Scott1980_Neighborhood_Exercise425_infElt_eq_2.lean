-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise425.infElt_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:34:44.749315+00:00
-- url     : https://prove2.me/submissions/52697ef5-570b-4d21-b849-fcdc1e183585

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Mathlib.Tactic
import Definitions.hex_42.hex_aa.Def_Scott1980_Neighborhood_Exercise425
import Theorems.hex_6e.hex_51.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_fixElement


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise425
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise425
theorem _root_.solution : consMap.toElementMap infElt = infElt :=
  toElementMap_fixElement consMap
end Scott1980.Neighborhood.Exercise425

-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise824.binOp_aStar_bStar_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:28:13.089368+00:00
-- url     : https://prove2.me/submissions/0a43431b-c1b0-450b-b69e-fb5f932139aa

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
import Theorems.hex_e1.hex_87.Thm_Scott1980_Neighborhood_Exercise824_toElementMap_fixElement_fst

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise824
theorem _root_.solution (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) :
    binOp s (aStar s t) (bStar s t) = aStar s t := by
  unfold binOp aStar bStar
  rw [toFilter_toApproxMap, toFilter_toApproxMap, pair_fst_snd, toElementMap_fixElement_fst]
end Scott1980.Neighborhood.Exercise824

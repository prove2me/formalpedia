-- Prove2me | solution 1 for Scott1980.Neighborhood.bigPsi_fix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:54:55.122703+00:00
-- url     : https://prove2.me/submissions/df21e3ac-87af-4976-9d38-c7307d12e158

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_4c.hex_fa.Def_Scott1980_Neighborhood_Exercise409
import Theorems.hex_d1.hex_09.Thm_Scott1980_Neighborhood_bigPsi_apply
import Theorems.hex_02.hex_4c.Thm_Scott1980_Neighborhood_toApproxMap_toFilter_fixMap
import Theorems.hex_0a.hex_bd.Thm_Scott1980_Neighborhood_ApproximableMap_ext_of_toElementMap
import Theorems.hex_6e.hex_51.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_fixElement
import Theorems.hex_f9.hex_49.Thm_Scott1980_Neighborhood_fixMap_toElementMap


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution (V : NeighborhoodSystem α) :
    (bigPsi V).toElementMap (toFilter (fixMap V)) = toFilter (fixMap V) := by
  apply (funSpaceEquiv (funSpace V V) V).injective
  rw [funSpaceEquiv_apply, funSpaceEquiv_apply]
  apply ext_of_toElementMap
  intro f
  rw [bigPsi_apply, toApproxMap_toFilter_fixMap, fixMap_toElementMap, toElementMap_fixElement]
end Scott1980.Neighborhood

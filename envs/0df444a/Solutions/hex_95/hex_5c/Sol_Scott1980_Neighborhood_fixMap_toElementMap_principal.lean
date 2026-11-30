-- Prove2me | solution 1 for Scott1980.Neighborhood.fixMap_toElementMap_principal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:32:20.28149+00:00
-- url     : https://prove2.me/submissions/68abee48-da45-423b-8a54-5856c5e412e0

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Theorems.hex_93.hex_81.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_ofMono_principal


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (V : NeighborhoodSystem α)
    {W : Set (ApproximableMap V V)} (hW : (funSpace V V).mem W) :
    (fixMap V).toElementMap ((funSpace V V).principal hW) =
      (toApproxMap ((funSpace V V).principal hW)).fixElement :=
  toElementMap_ofMono_principal _ _ W hW
end Scott1980.Neighborhood

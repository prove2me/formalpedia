-- Prove2me | solution 1 for Scott1980.Neighborhood.toApproxMap_constFunMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:31:57.054416+00:00
-- url     : https://prove2.me/submissions/dc0c453a-4ccf-4935-87ea-308e8990a871

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_e3.hex_ca.Thm_Scott1980_Neighborhood_toElementMap_curry_apply


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)
namespace Scott1980.Neighborhood
theorem _root_.solution (b : B.Element) (a : A.Element) :
    (toApproxMap ((constFunMap A B).toElementMap b)).toElementMap a = b := by
  rw [constFunMap, toElementMap_curry_apply, toElementMap_proj₀, fst_pair]
end Scott1980.Neighborhood

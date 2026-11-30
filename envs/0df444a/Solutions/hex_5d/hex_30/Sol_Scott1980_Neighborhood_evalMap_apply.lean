-- Prove2me | solution 1 for Scott1980.Neighborhood.evalMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:54:23.087225+00:00
-- url     : https://prove2.me/submissions/2eee3899-ac9f-447f-a7eb-96b6f78c3621

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Theorems.hex_0b.hex_53.Thm_P2M_Scott1980_Neighborhood_toElementMap__eval_13cbf9892ae6
import Theorems.hex_53.hex_c9.Thm_P2M_Scott1980_Neighborhood_toElementMap__toMap__bc6edf1281b9


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₂ : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution (φ : (funSpace V₁ V₂).Element) (x : V₁.Element) :
    (evalMap V₁ V₂).toElementMap (pair φ x) = (toApproxMap φ).toElementMap x := by
  rw [evalMap, ← toElementMap₂_toMap₂, toMap₂_ofMap₂, toElementMap₂_eval]
end Scott1980.Neighborhood

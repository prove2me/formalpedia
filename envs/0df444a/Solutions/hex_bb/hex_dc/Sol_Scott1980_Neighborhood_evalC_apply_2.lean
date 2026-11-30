-- Prove2me | solution 2 for Scott1980.Neighborhood.evalC_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:35:13.401128+00:00
-- url     : https://prove2.me/submissions/5da15c4d-6632-4cd2-92cf-c6a5fea66c0c

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Theorems.hex_5d.hex_30.Thm_Scott1980_Neighborhood_evalMap_apply


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution (φ : (funSpace V₀ V₁).Element) (x : V₀.Element) :
    (evalC V₀ V₁).toElementMap (pair φ x) = (toApproxMap φ).toElementMap x := by
  rw [evalC, evalMap_apply]
end Scott1980.Neighborhood

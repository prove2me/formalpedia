-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise507.lam_two_vars
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:21.433857+00:00
-- url     : https://prove2.me/submissions/83daedb9-0e33-4f82-a773-40f9c26fe4d1

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_97.hex_18.Def_Scott1980_Neighborhood_Exercise507
import Theorems.hex_e3.hex_ca.Thm_Scott1980_Neighborhood_toElementMap_curry_apply


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise507
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ} {V₃ : NeighborhoodSystem δ}
namespace Scott1980.Neighborhood.Exercise507
theorem _root_.solution (g : ApproximableMap (prod V₀ V₁) V₂) (x : V₀.Element) (y : V₁.Element) :
    (toApproxMap ((curry g).toElementMap x)).toElementMap y = g.toElementMap (pair x y) :=
  toElementMap_curry_apply g x y
end Scott1980.Neighborhood.Exercise507

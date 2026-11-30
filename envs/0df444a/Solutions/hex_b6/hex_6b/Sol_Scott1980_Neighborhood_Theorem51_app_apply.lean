-- Prove2me | solution 1 for Scott1980.Neighborhood.Theorem51.app_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:36:24.643823+00:00
-- url     : https://prove2.me/submissions/2d6e23ed-a403-495e-b193-827b2a91bcd6

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_87.hex_3e.Def_Scott1980_Neighborhood_Theorem51
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_5d.hex_30.Thm_Scott1980_Neighborhood_evalMap_apply
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem51
namespace Scott1980.Neighborhood.Theorem51
theorem _root_.solution (F : ApproximableMap V₂ (funSpace V₀ V₁)) (G : ApproximableMap V₂ V₀)
    (w : V₂.Element) :
    ((evalMap V₀ V₁).comp (paired F G)).toElementMap w
      = (toApproxMap (F.toElementMap w)).toElementMap (G.toElementMap w) := by
  rw [toElementMap_comp, toElementMap_paired, evalMap_apply]
end Scott1980.Neighborhood.Theorem51

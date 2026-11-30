-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise507.surjective_pairing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:08.026134+00:00
-- url     : https://prove2.me/submissions/de8ced0c-09b9-4c64-bb16-94ef9cc736f9

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_97.hex_18.Def_Scott1980_Neighborhood_Exercise507

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise507
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ} {V₃ : NeighborhoodSystem δ}
namespace Scott1980.Neighborhood.Exercise507
theorem _root_.solution (z : (prod V₀ V₁).Element) :
    pair ((proj₀ V₀ V₁).toElementMap z) ((proj₁ V₀ V₁).toElementMap z) = z := by
  rw [toElementMap_proj₀, toElementMap_proj₁, pair_fst_snd]
end Scott1980.Neighborhood.Exercise507

-- Prove2me | solution 2 for Scott1980.Neighborhood.prod_assoc_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:29:00.74796+00:00
-- url     : https://prove2.me/submissions/77878141-bea2-43e2-8782-f25b1731026f

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
namespace Scott1980.Neighborhood
theorem _root_.solution : prod V₀ (prod V₁ V₂) ≅ᴰ prod (prod V₀ V₁) V₂ :=
  ⟨prodAssocD V₀ V₁ V₂⟩
end Scott1980.Neighborhood

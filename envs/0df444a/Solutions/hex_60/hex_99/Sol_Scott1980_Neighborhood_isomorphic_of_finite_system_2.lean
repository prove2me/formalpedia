-- Prove2me | solution 2 for Scott1980.Neighborhood.isomorphic_of_finite_system
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:49:38.420454+00:00
-- url     : https://prove2.me/submissions/a001ec4f-7fab-4d26-a9ff-f641ab79ca64

import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_80.hex_b0.Def_Scott1980_Neighborhood_Exercise628
import Theorems.hex_ec.hex_ab.Thm_Scott1980_Neighborhood_isomorphic_of_trianglelefteq_both
import Theorems.hex_49.hex_93.Thm_Scott1980_Neighborhood_finite_element_of_isFinite

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution (hD : D.IsFinite) (hE : E.IsFinite)
    (h₁ : D ⊴ E) (h₂ : E ⊴ D) : D ≅ᴰ E := by
  have := finite_element_of_isFinite hD
  have := finite_element_of_isFinite hE
  exact isomorphic_of_trianglelefteq_both h₁ h₂
end Scott1980.Neighborhood

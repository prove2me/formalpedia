-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise510.smash_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:58:46.95108+00:00
-- url     : https://prove2.me/submissions/a28c83e8-26c2-4a9e-9b9d-936a6f324c33

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
namespace Scott1980.Neighborhood.Exercise510
theorem _root_.solution {W : Set (α ⊕ β)} :
    (smash V₀ V₁).mem W ↔
      W = prodNbhd V₀.master V₁.master ∨ SmashProper V₀ V₁ W := Iff.rfl
end Scott1980.Neighborhood.Exercise510

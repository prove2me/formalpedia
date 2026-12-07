-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise510.smash_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:08:34.086478+00:00
-- url     : https://prove2.me/submissions/4b91cc3b-0a42-4a0f-9e78-11f9f71b7638

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
theorem solution {W : Set (α ⊕ β)} :
    (smash V₀ V₁).mem W ↔
      W = prodNbhd V₀.master V₁.master ∨ SmashProper V₀ V₁ W := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

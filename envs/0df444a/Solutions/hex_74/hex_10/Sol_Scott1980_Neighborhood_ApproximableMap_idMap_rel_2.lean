-- Prove2me | solution 2 for Scott1980.Neighborhood.ApproximableMap.idMap_rel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:05:00.696008+00:00
-- url     : https://prove2.me/submissions/4a8846df-a795-43d1-b20c-cb7aa4d92300

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
theorem solution {V : NeighborhoodSystem α} {X Y : Set α} :
    (idMap V).rel X Y ↔ V.mem X ∧ V.mem Y ∧ X ⊆ Y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

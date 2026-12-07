-- Prove2me | solution 2 for Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:03.059453+00:00
-- url     : https://prove2.me/submissions/f860a095-71c9-453f-b905-b04cbb930b64

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
theorem solution (f : ApproximableMap V₀ V₁) (x : V₀.Element) {Y : Set β} :
    (f.toElementMap x).mem Y ↔ ∃ X, x.mem X ∧ f.rel X Y := by 
  exact Iff.rfl

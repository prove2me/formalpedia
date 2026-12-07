-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.mem_iInter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:56:24.584875+00:00
-- url     : https://prove2.me/submissions/e069c4ae-d005-4d98-a355-c160891c8b0a

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
theorem solution (x : ℕ → V.Element) {X : Set α} :
    (V.iInter x).mem X ↔ ∀ n, (x n).mem X := by 
  exact Iff.rfl

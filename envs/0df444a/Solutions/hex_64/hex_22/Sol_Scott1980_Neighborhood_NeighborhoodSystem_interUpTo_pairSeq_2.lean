-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.interUpTo_pairSeq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:17:17.98748+00:00
-- url     : https://prove2.me/submissions/dc94ef1a-ed91-45f1-9bff-f52dac697348

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Mathlib.Tactic
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
theorem solution (U W : Set α) :
    V.interUpTo (pairSeq U W) 2 = V.master ∩ U ∩ W := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

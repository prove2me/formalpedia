-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise425.C1_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:03.716653+00:00
-- url     : https://prove2.me/submissions/5b5b8cec-f5d4-4485-97bc-744610294217

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Mathlib.Tactic
import Definitions.hex_42.hex_aa.Def_Scott1980_Neighborhood_Exercise425
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise425
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
theorem solution {X : Set ℕ} : C1.mem X ↔ memC1 X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

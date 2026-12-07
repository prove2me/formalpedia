-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise220.mem_predSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:33.809631+00:00
-- url     : https://prove2.me/submissions/f78e0ed1-4b2b-4a91-bfe4-674110b849e5

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_d1.hex_56.Def_Scott1980_Neighborhood_Exercise220
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise220
open Scott1980.Neighborhood NeighborhoodSystem
theorem solution {S : Set ℕ} {n : ℕ} : n ∈ predSet S ↔ n + 1 ∈ S := by 
  exact Iff.rfl

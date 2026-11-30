-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise220.mem_predSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:02:39.951158+00:00
-- url     : https://prove2.me/submissions/5d1d527b-deaa-48dc-b7fe-e28315a6f2dc

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_d1.hex_56.Def_Scott1980_Neighborhood_Exercise220

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise220
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise220
theorem _root_.solution {S : Set ℕ} {n : ℕ} : n ∈ predSet S ↔ n + 1 ∈ S := Iff.rfl
end Scott1980.Neighborhood.Exercise220

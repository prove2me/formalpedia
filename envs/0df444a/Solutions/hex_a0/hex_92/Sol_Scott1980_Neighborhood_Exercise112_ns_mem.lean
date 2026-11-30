-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise112.ns_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:43:35.046376+00:00
-- url     : https://prove2.me/submissions/91e30f1e-791a-419a-ad5f-796669e01a70

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise112
theorem _root_.solution {X : Set ℕ} : neighborhoodSystem.mem X ↔ ∃ n, X = tail n := Iff.rfl
end Scott1980.Neighborhood.Exercise112

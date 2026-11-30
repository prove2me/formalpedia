-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise425.C1_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:00:52.624815+00:00
-- url     : https://prove2.me/submissions/bc4ca3a6-4cfe-42d2-b6ae-a64b1a199852

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Mathlib.Tactic
import Definitions.hex_42.hex_aa.Def_Scott1980_Neighborhood_Exercise425

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise425
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise425
theorem _root_.solution {X : Set ℕ} : C1.mem X ↔ memC1 X := Iff.rfl
end Scott1980.Neighborhood.Exercise425

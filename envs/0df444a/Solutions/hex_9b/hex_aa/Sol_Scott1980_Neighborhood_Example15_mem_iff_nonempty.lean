-- Prove2me | solution 1 for Scott1980.Neighborhood.Example15.mem_iff_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:05.62838+00:00
-- url     : https://prove2.me/submissions/e2af9a8d-8b0d-4a4d-9716-4f93d483c8cb

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example15
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example15
theorem _root_.solution (X : Set Token) : neighborhoodSystem.mem X ↔ X.Nonempty := Iff.rfl
end Scott1980.Neighborhood.Example15

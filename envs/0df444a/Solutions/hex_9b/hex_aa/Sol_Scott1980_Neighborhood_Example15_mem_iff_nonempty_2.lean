-- Prove2me | solution 2 for Scott1980.Neighborhood.Example15.mem_iff_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:51:35.924738+00:00
-- url     : https://prove2.me/submissions/7f480ed6-89d8-4a75-8fc0-a45e1aec4639

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example15
open NeighborhoodSystem
theorem solution (X : Set Token) : neighborhoodSystem.mem X ↔ X.Nonempty := by 
  first | exact Iff.rfl | rfl | simp | tauto

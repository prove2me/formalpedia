-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise722.Ssys_master
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:49.788073+00:00
-- url     : https://prove2.me/submissions/a51cb29b-ba27-4ae2-8674-d6c4b88ab93f

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap
theorem solution : Ssys.master = Set.univ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

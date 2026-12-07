-- Prove2me | solution 2 for Scott1980.Neighborhood.Example24.out_true_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:29.988136+00:00
-- url     : https://prove2.me/submissions/2205bff0-81b2-4147-9072-7c5eb8b61012

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
theorem solution (t : Str) : out (true :: false :: t) = false :: t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

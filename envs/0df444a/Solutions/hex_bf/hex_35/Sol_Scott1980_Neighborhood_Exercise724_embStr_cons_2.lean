-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise724.embStr_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:27.531488+00:00
-- url     : https://prove2.me/submissions/c19ba01f-65c9-40d3-b1d4-2f855a60dcd9

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
theorem solution (b : Bool) (s : ExampleB.Str) : embStr (b :: s) = bitToNat b :: embStr s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

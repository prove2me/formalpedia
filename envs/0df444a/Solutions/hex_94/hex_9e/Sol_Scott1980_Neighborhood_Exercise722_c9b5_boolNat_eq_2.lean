-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise722.c9b5_boolNat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:00.823097+00:00
-- url     : https://prove2.me/submissions/811ef0c7-b9ac-4453-9231-e21c42beccf2

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_03.hex_fd.Def_Scott1980_Neighborhood_Exercise722Presentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open Set Domain.Recursive
set_option maxHeartbeats 5000000
theorem solution (b : Bool) : Domain.Recursive.c9b5_boolNat b = boolNat b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

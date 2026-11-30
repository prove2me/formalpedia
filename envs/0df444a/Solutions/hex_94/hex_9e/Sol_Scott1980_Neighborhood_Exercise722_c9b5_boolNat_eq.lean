-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.c9b5_boolNat_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:05:15.918705+00:00
-- url     : https://prove2.me/submissions/7a393cf2-70f0-4f22-b63e-2c766898a8e7

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_03.hex_fd.Def_Scott1980_Neighborhood_Exercise722Presentation

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open Set Domain.Recursive
set_option maxHeartbeats 5000000
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (b : Bool) : Domain.Recursive.c9b5_boolNat b = boolNat b := by
  cases b <;> rfl
end Scott1980.Neighborhood.Exercise722

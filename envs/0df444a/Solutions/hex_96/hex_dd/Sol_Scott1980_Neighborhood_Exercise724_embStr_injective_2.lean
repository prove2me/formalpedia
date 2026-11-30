-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise724.embStr_injective
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T04:29:56.316481+00:00
-- url     : https://prove2.me/submissions/c268c1d4-0988-462a-8c24-33c3f4ceb89f

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Mathlib.Tactic

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
theorem _root_.solution : Function.Injective embStr  := by
  intros
  unfold embStr
  simp
  done


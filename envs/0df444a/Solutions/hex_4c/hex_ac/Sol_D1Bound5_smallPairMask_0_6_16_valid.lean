-- Prove2me | solution 1 for D1Bound5.smallPairMask_0_6_16_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:55:59.202811+00:00
-- url     : https://prove2.me/submissions/887155f8-61d7-4b53-ac9d-acbfe88cd588

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_ab.hex_6a.Def_D1Bound5_CoordinateSquareMaskCheck_Definitions
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_b4.hex_42.Def_D1Bound5_SmallPairSieve_0_6_Definitions
import Theorems.hex_5c.hex_ff.Thm_D1Bound5_coordinateSquareMaskCheck_sound

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0


















































theorem _root_.solution : CoordinateSquareMaskValid 0 6 58 smallPairMask_0_6_16 := by
  apply coordinateSquareMaskCheck_sound
  decide +kernel





























end D1Bound5
end

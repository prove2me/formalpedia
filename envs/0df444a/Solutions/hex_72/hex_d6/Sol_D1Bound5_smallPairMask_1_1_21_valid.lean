-- Prove2me | solution 1 for D1Bound5.smallPairMask_1_1_21_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:50:50.523991+00:00
-- url     : https://prove2.me/submissions/56423170-585b-42cf-b1ef-34019e3507a0

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_ab.hex_6a.Def_D1Bound5_CoordinateSquareMaskCheck_Definitions
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions
import Theorems.hex_5c.hex_ff.Thm_D1Bound5_coordinateSquareMaskCheck_sound

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

































































theorem _root_.solution : CoordinateSquareMaskValid 1 1 78 smallPairMask_1_1_21 := by
  apply coordinateSquareMaskCheck_sound
  decide +kernel














end D1Bound5
end

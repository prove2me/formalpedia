-- Prove2me | solution 2 for D1Bound5.firstPair_0_3_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:42:27.937489+00:00
-- url     : https://prove2.me/submissions/8fcb29c2-747a-45ae-97a7-4ca50c6f6f07

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_b2.hex_1a.Def_D1Bound5_FirstPairData_Definitions
import Definitions.hex_49.hex_02.Def_D1Bound5_OneSmallFiniteCheck_Definitions
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open QuadInt
theorem solution :
    firstPairClassifiedBool smallDisk_0_3 smallDisk_0_3 (firstPairTable 0 3) = true := by
  first | rfl | decide

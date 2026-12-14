-- Prove2me | solution 2 for D1Bound5.firstPair_0_4_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:42:28.044382+00:00
-- url     : https://prove2.me/submissions/03119c05-e91e-4b59-a6b9-688e4b88d51d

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
    firstPairClassifiedBool smallDisk_0_4 smallDisk_0_4 (firstPairTable 0 4) = true := by
  first | rfl | decide

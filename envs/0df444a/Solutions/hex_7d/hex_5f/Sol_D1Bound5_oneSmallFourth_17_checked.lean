-- Prove2me | solution 1 for D1Bound5.oneSmallFourth_17_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:20:03.581781+00:00
-- url     : https://prove2.me/submissions/42a65770-7c91-4969-8354-85da210ba5f9

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_1e.hex_0c.Def_D1Bound5_OneSmallDisks_Definitions
import Definitions.hex_49.hex_02.Def_D1Bound5_OneSmallFiniteCheck_Definitions
import Definitions.hex_72.hex_35.Def_D1Bound5_OneSmallFourthData3_Definitions
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000











theorem _root_.solution :
    oneSmallFourthGrowthBool oneSmallPairA_12 oneSmallPairB_12 oneSmallTripleS_17
      oneSmallTripleCutoff_17 oneSmallDisk_300_1_1 = true := by
  decide +kernel













































end D1Bound5
end

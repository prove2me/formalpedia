-- Prove2me | solution 1 for D1Bound5.oneSmallThirds_13_complete
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:47:06.550762+00:00
-- url     : https://prove2.me/submissions/ca363627-da70-4418-997d-41de1f1d9dac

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
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_1e.hex_0c.Def_D1Bound5_OneSmallDisks_Definitions
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Theorems.hex_4b.hex_d1.Thm_D1Bound5_oneSmallDisk_224_1_1_eq
import Theorems.hex_0d.hex_e6.Thm_D1Bound5_oneSmallThirdCovered_of_checked
import Theorems.hex_5d.hex_82.Thm_D1Bound5_oneSmallThirds_13_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000















































































































theorem _root_.solution (s : QuadInt 1 1) (hbound : s.norm ≤ 224)
    (horder : oneSmallPairB_13.norm ≤ s.norm)
    (ha : s ≠ oneSmallPairA_13) (hb : s ≠ oneSmallPairB_13)
    (hpair : PairExtension oneSmallPairA_13 oneSmallPairB_13 s) : s ∈ oneSmallThirds_13 := by
  apply oneSmallThirdCovered_of_checked (by decide) oneSmallPairA_13 oneSmallPairB_13
    oneSmallDisk_224_1_1 oneSmallThirds_13 ?_ oneSmallThirds_13_checked s hbound horder ha hb hpair
  intro q hq; rw [oneSmallDisk_224_1_1_eq, List.mem_toFinset] at hq; exact hq

















































































































































































































end D1Bound5
end

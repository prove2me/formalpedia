-- Prove2me | solution 1 for D1Bound5.oneSmallThirds_29_complete
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:45:41.769283+00:00
-- url     : https://prove2.me/submissions/a39c2fc2-6931-40d1-bd9a-1db8569c1b3a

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
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Theorems.hex_56.hex_57.Thm_D1Bound5_oneSmallDisk_224_1_2_eq
import Theorems.hex_0d.hex_e6.Thm_D1Bound5_oneSmallThirdCovered_of_checked
import Theorems.hex_9f.hex_05.Thm_D1Bound5_oneSmallThirds_29_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000















































































































































































































































theorem _root_.solution (s : QuadInt 1 2) (hbound : s.norm ≤ 224)
    (horder : oneSmallPairB_29.norm ≤ s.norm)
    (ha : s ≠ oneSmallPairA_29) (hb : s ≠ oneSmallPairB_29)
    (hpair : PairExtension oneSmallPairA_29 oneSmallPairB_29 s) : s ∈ oneSmallThirds_29 := by
  apply oneSmallThirdCovered_of_checked (by decide) oneSmallPairA_29 oneSmallPairB_29
    oneSmallDisk_224_1_2 oneSmallThirds_29 ?_ oneSmallThirds_29_checked s hbound horder ha hb hpair
  intro q hq; rw [oneSmallDisk_224_1_2_eq, List.mem_toFinset] at hq; exact hq

















































































end D1Bound5
end

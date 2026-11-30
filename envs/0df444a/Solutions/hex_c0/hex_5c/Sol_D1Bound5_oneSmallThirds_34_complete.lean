-- Prove2me | solution 1 for D1Bound5.oneSmallThirds_34_complete
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:45:47.765066+00:00
-- url     : https://prove2.me/submissions/1734411d-bdb2-470b-b762-7eb646af7a9d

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
import Theorems.hex_b7.hex_c9.Thm_D1Bound5_oneSmallDisk_224_1_4_eq
import Theorems.hex_0d.hex_e6.Thm_D1Bound5_oneSmallThirdCovered_of_checked
import Theorems.hex_8b.hex_42.Thm_D1Bound5_oneSmallThirds_34_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000























































































































































































































































































theorem _root_.solution (s : QuadInt 1 4) (hbound : s.norm ≤ 224)
    (horder : oneSmallPairB_34.norm ≤ s.norm)
    (ha : s ≠ oneSmallPairA_34) (hb : s ≠ oneSmallPairB_34)
    (hpair : PairExtension oneSmallPairA_34 oneSmallPairB_34 s) : s ∈ oneSmallThirds_34 := by
  apply oneSmallThirdCovered_of_checked (by decide) oneSmallPairA_34 oneSmallPairB_34
    oneSmallDisk_224_1_4 oneSmallThirds_34 ?_ oneSmallThirds_34_checked s hbound horder ha hb hpair
  intro q hq; rw [oneSmallDisk_224_1_4_eq, List.mem_toFinset] at hq; exact hq









































end D1Bound5
end

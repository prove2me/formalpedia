-- Prove2me | solution 1 for D1Bound5.oneSmallFourth_51_growth
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:44:25.920069+00:00
-- url     : https://prove2.me/submissions/394ed5b4-0957-4497-a6a5-9d700cd57cc0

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
import Definitions.hex_f5.hex_a1.Def_D1Bound5_OneSmallFourthData7_Definitions
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002
import Theorems.hex_f0.hex_5d.Thm_D1Bound5_oneSmallDisk_300_1_6_eq
import Theorems.hex_3e.hex_3f.Thm_D1Bound5_oneSmallFourthGrowth_of_checked
import Theorems.hex_92.hex_fc.Thm_D1Bound5_oneSmallFourth_51_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000



























theorem _root_.solution (z : QuadInt 1 6)
    (hz : z.norm < oneSmallTripleCutoff_51)
    (ha : ∃ q, q*q = oneSmallPairA_37*z+1)
    (hb : ∃ q, q*q = oneSmallPairB_37*z+1)
    (hs : ∃ q, q*q = oneSmallTripleS_51*z+1) :
    z.norm ≤ 4*oneSmallPairB_37.norm*oneSmallTripleS_51.norm := by
  apply oneSmallFourthGrowth_of_checked (by decide)
    oneSmallPairA_37 oneSmallPairB_37 oneSmallTripleS_51
    (by decide) (by decide) oneSmallTripleCutoff_51 (by decide)
    oneSmallDisk_300_1_6 ?_ oneSmallFourth_51_checked z hz ha hb hs
  intro q hq; rw [oneSmallDisk_300_1_6_eq, List.mem_toFinset] at hq; exact hq





























end D1Bound5
end

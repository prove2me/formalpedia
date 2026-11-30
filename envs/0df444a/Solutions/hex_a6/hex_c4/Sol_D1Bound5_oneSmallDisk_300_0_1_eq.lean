-- Prove2me | solution 1 for D1Bound5.oneSmallDisk_300_0_1_eq
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:24:18.086015+00:00
-- url     : https://prove2.me/submissions/e9d73887-123b-460e-9092-53700839204f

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
import Definitions.hex_62.hex_33.Def_D1Bound5_FastDiskList_Definitions
import Definitions.hex_1e.hex_0c.Def_D1Bound5_OneSmallDisks_Definitions
import Theorems.hex_3c.hex_54.Thm_D1Bound5_QuadInt_fastDiskList_toFinset

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000







theorem _root_.solution : disk 0 1 300 = oneSmallDisk_300_0_1.toFinset := by
  have h : fastDiskList 0 1 300 = oneSmallDisk_300_0_1 := by decide +kernel
  rw [← fastDiskList_toFinset, h]









































































end D1Bound5
end

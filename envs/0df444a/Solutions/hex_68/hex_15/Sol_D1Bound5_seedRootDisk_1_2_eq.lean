-- Prove2me | solution 1 for D1Bound5.seedRootDisk_1_2_eq
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:24:02.448974+00:00
-- url     : https://prove2.me/submissions/658d4377-5ee3-4b0f-ba97-3510214177dd

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_62.hex_33.Def_D1Bound5_FastDiskList_Definitions
import Definitions.hex_a3.hex_06.Def_D1Bound5_PairSeedDisks_Definitions
import Theorems.hex_3c.hex_54.Thm_D1Bound5_QuadInt_fastDiskList_toFinset

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000











theorem _root_.solution : disk 1 2 132 = seedRootDisk_1_2.toFinset := by
  have h : fastDiskList 1 2 132 = seedRootDisk_1_2 := by decide +kernel
  rw [← fastDiskList_toFinset, h]

end D1Bound5
end

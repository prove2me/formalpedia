-- Prove2me | solution 1 for D1Bound5.smallPair_classified_0_4
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:39:55.548019+00:00
-- url     : https://prove2.me/submissions/06b72e17-5b6c-462e-9a91-da270f5524cd

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_a5.hex_20.Def_D1Bound5_SmallPairClassificationCheck_Definitions
import Definitions.hex_01.hex_08.Def_D1Bound5_SmallPairClassificationData_Definitions
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions
import Theorems.hex_d6.hex_4e.Thm_D1Bound5_smallDisk_0_4_eq
import Theorems.hex_6e.hex_98.Thm_D1Bound5_smallPairClassified_of_explicit_list
import Theorems.hex_c8.hex_7c.Thm_D1Bound5_smallPairs_0_4_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000





























































































theorem _root_.solution
    (a b : QuadInt 0 4) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hroot : ∃ r, r*r = a*b+1) (hnondeg : a*b+1 ≠ 0)
    (hNa : a.norm ≤ 8) (hNb : b.norm ≤ 8) :
    pairCoordinates a b ∈ smallPairTable 0 4 := by
  apply smallPairClassified_of_explicit_list (by decide) smallDisk_0_4
    (smallPairTable 0 4) ?_ smallPairs_0_4_checked a b ha hb hab hroot hnondeg hNa hNb
  intro z hz
  rw [smallDisk_0_4_eq, List.mem_toFinset] at hz
  exact hz



















































end D1Bound5
end

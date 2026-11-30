-- Prove2me | solution 1 for D1Bound5.smallPair_classified_1_4
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:49:36.279653+00:00
-- url     : https://prove2.me/submissions/ef020d7e-12f2-42ce-8b83-a6ced7e7361f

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
import Theorems.hex_6d.hex_ed.Thm_D1Bound5_smallDisk_1_4_eq
import Theorems.hex_6e.hex_98.Thm_D1Bound5_smallPairClassified_of_explicit_list
import Theorems.hex_99.hex_8d.Thm_D1Bound5_smallPairs_1_4_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000





























































































































theorem _root_.solution
    (a b : QuadInt 1 4) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hroot : ∃ r, r*r = a*b+1) (hnondeg : a*b+1 ≠ 0)
    (hNa : a.norm ≤ 8) (hNb : b.norm ≤ 8) :
    pairCoordinates a b ∈ smallPairTable 1 4 := by
  apply smallPairClassified_of_explicit_list (by decide) smallDisk_1_4
    (smallPairTable 1 4) ?_ smallPairs_1_4_checked a b ha hb hab hroot hnondeg hNa hNb
  intro z hz
  rw [smallDisk_1_4_eq, List.mem_toFinset] at hz
  exact hz



















end D1Bound5
end

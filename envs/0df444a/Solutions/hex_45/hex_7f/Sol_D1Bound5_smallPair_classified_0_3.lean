-- Prove2me | solution 1 for D1Bound5.smallPair_classified_0_3
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:36:38.056837+00:00
-- url     : https://prove2.me/submissions/13af1b6e-b08e-48e1-a20a-98d153b931ab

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
import Theorems.hex_19.hex_ac.Thm_D1Bound5_smallDisk_0_3_eq
import Theorems.hex_6e.hex_98.Thm_D1Bound5_smallPairClassified_of_explicit_list
import Theorems.hex_01.hex_1b.Thm_D1Bound5_smallPairs_0_3_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

























































































theorem _root_.solution
    (a b : QuadInt 0 3) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hroot : ∃ r, r*r = a*b+1) (hnondeg : a*b+1 ≠ 0)
    (hNa : a.norm ≤ 8) (hNb : b.norm ≤ 8) :
    pairCoordinates a b ∈ smallPairTable 0 3 := by
  apply smallPairClassified_of_explicit_list (by decide) smallDisk_0_3
    (smallPairTable 0 3) ?_ smallPairs_0_3_checked a b ha hb hab hroot hnondeg hNa hNb
  intro z hz
  rw [smallDisk_0_3_eq, List.mem_toFinset] at hz
  exact hz























































end D1Bound5
end

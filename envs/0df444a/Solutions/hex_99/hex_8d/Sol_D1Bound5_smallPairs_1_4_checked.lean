-- Prove2me | solution 1 for D1Bound5.smallPairs_1_4_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:53:58.961264+00:00
-- url     : https://prove2.me/submissions/dcec1e84-51c7-4f8b-a745-0f23b7dda40a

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
import Definitions.hex_a5.hex_20.Def_D1Bound5_SmallPairClassificationCheck_Definitions
import Definitions.hex_01.hex_08.Def_D1Bound5_SmallPairClassificationData_Definitions
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000



























































































































theorem _root_.solution :
    smallPairClassifiedBool smallDisk_1_4 (smallPairTable 1 4) = true := by
  decide +kernel





















end D1Bound5
end

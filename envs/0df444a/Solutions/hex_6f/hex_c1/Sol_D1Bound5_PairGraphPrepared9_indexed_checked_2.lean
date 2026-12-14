-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared9.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.167843+00:00
-- url     : https://prove2.me/submissions/d85d939b-8e05-4e1a-93a4-e1f2073e6b6a

import Init
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_fd.hex_95.Def_D1Bound5_SmallPairGraphData9_Definitions_001
import Definitions.hex_61.hex_fe.Def_D1Bound5_SmallPairGraphData9_Definitions_002
import Definitions.hex_8c.hex_e6.Def_D1Bound5_SmallPairGraphData9_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open QuadInt
open PairGraphPrepared9
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_9 smallPairB_9 anchorRoot
      (10^1100) smallPairClosure_9 witnesses destinations = true := by
  first | rfl | decide

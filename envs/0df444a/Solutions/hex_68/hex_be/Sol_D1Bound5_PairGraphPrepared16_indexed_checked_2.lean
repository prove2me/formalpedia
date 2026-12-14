-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared16.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:15.229193+00:00
-- url     : https://prove2.me/submissions/68f7714e-06c9-4333-bd45-c048083478d9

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
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_18.hex_97.Def_D1Bound5_SmallPairGraphInputs16_Definitions_001
import Definitions.hex_ce.hex_51.Def_D1Bound5_SmallPairGraphWitnessData16_Definitions_001
import Definitions.hex_b8.hex_d9.Def_D1Bound5_SmallPairGraphWitnessData16_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared16
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_16 smallPairB_16 anchorRoot
      (10^1100) smallPairClosure_16 witnesses destinations = true := by
  first | rfl | decide

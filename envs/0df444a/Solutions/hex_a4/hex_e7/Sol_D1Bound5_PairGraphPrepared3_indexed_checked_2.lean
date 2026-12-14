-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared3.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.151136+00:00
-- url     : https://prove2.me/submissions/bb8231db-8e3b-4111-8627-fde8467e9006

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
import Definitions.hex_87.hex_99.Def_D1Bound5_SmallPairGraphInputs3_Definitions_001
import Definitions.hex_ed.hex_a4.Def_D1Bound5_SmallPairGraphInputs3_Definitions_002
import Definitions.hex_9f.hex_bb.Def_D1Bound5_SmallPairGraphWitnessData3_Definitions_001
import Definitions.hex_ee.hex_d4.Def_D1Bound5_SmallPairGraphWitnessData3_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared3
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_3 smallPairB_3 anchorRoot
      (10^1100) smallPairClosure_3 witnesses destinations = true := by
  first | rfl | decide

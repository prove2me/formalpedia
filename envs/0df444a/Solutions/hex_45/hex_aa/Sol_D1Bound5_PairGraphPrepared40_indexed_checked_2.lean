-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared40.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.997659+00:00
-- url     : https://prove2.me/submissions/ae3d62a7-24aa-4cb2-89a2-0746cb43c82a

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
import Definitions.hex_9d.hex_35.Def_D1Bound5_SmallPairGraphInputs40_Definitions_001
import Definitions.hex_fd.hex_2a.Def_D1Bound5_SmallPairGraphWitnessData40_Definitions_001
import Definitions.hex_ad.hex_cf.Def_D1Bound5_SmallPairGraphWitnessData40_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared40
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_40 smallPairB_40 anchorRoot
      (10^1100) smallPairClosure_40 witnesses destinations = true := by
  first | rfl | decide

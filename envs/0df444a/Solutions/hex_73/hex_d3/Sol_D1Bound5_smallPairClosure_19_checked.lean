-- Prove2me | solution 1 for D1Bound5.smallPairClosure_19_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:02:09.166995+00:00
-- url     : https://prove2.me/submissions/445aa13c-e208-432c-9fab-b9200192b3eb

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
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_f0.hex_50.Def_D1Bound5_SmallPairGraphInputs19_Definitions_001
import Definitions.hex_db.hex_cc.Def_D1Bound5_SmallPairGraphInputs19_Definitions_002
import Definitions.hex_a4.hex_74.Def_D1Bound5_SmallPairGraphWitnessData19_Definitions_001
import Definitions.hex_a0.hex_33.Def_D1Bound5_SmallPairGraphWitnessData19_Definitions_003
import Theorems.hex_6d.hex_20.Thm_D1Bound5_PairGraphPrepared19_indexed_checked
import Theorems.hex_72.hex_ad.Thm_D1Bound5_pairClosureBool_of_indexed_witness_checked

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared19



theorem _root_.solution :
    pairClosureBool smallPairA_19 smallPairB_19
      (10^1100) smallPairClosure_19 = true :=
  pairClosureBool_of_indexed_witness_checked (by decide) smallPairA_19 smallPairB_19 anchorRoot
    (10^1100) smallPairClosure_19 witnesses destinations PairGraphPrepared19.indexed_checked

end D1Bound5
end

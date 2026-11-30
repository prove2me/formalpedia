-- Prove2me | solution 1 for D1Bound5.smallPairClosure_34_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:21:28.46843+00:00
-- url     : https://prove2.me/submissions/2043e3d2-4052-4248-8f28-f52271ec8bc1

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
import Definitions.hex_aa.hex_b6.Def_D1Bound5_SmallPairGraphInputs34_Definitions_001
import Definitions.hex_66.hex_40.Def_D1Bound5_SmallPairGraphInputs34_Definitions_002
import Definitions.hex_3d.hex_6c.Def_D1Bound5_SmallPairGraphWitnessData34_Definitions_001
import Definitions.hex_b5.hex_78.Def_D1Bound5_SmallPairGraphWitnessData34_Definitions_003
import Theorems.hex_c6.hex_db.Thm_D1Bound5_PairGraphPrepared34_indexed_checked
import Theorems.hex_72.hex_ad.Thm_D1Bound5_pairClosureBool_of_indexed_witness_checked

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared34



theorem _root_.solution :
    pairClosureBool smallPairA_34 smallPairB_34
      (10^1100) smallPairClosure_34 = true :=
  pairClosureBool_of_indexed_witness_checked (by decide) smallPairA_34 smallPairB_34 anchorRoot
    (10^1100) smallPairClosure_34 witnesses destinations PairGraphPrepared34.indexed_checked

end D1Bound5
end

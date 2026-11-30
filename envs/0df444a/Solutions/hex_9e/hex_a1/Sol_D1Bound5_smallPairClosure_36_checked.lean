-- Prove2me | solution 1 for D1Bound5.smallPairClosure_36_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:26:10.960752+00:00
-- url     : https://prove2.me/submissions/b00d7534-68a3-4922-80d2-217665df9234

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
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_42.hex_c1.Def_D1Bound5_SmallPairGraphInputs36_Definitions_001
import Definitions.hex_ea.hex_ca.Def_D1Bound5_SmallPairGraphInputs36_Definitions_002
import Definitions.hex_db.hex_7a.Def_D1Bound5_SmallPairGraphWitnessData36_Definitions_001
import Definitions.hex_78.hex_e2.Def_D1Bound5_SmallPairGraphWitnessData36_Definitions_003
import Definitions.hex_18.hex_32.Def_D1Bound5_SmallPairPureClosureData36Destinations_Definitions
import Definitions.hex_c2.hex_b4.Def_D1Bound5_SmallPairPureClosureData36_Definitions
import Theorems.hex_ff.hex_15.Thm_D1Bound5_PairGraphPrepared36_indexed_coverage_checked
import Theorems.hex_26.hex_bd.Thm_D1Bound5_PairLightClosurePrepared36_original_witnesses_checked
import Theorems.hex_72.hex_ad.Thm_D1Bound5_pairClosureBool_of_indexed_witness_checked
import Theorems.hex_30.hex_35.Thm_D1Bound5_pairClosureIndexedWitnessBool_of_checked_parts

section
namespace D1Bound5.PairLightClosurePrepared36
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0










theorem original_indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_36 smallPairB_36 PairGraphPrepared36.anchorRoot
      (10^1100) smallPairClosure_36 PairGraphPrepared36.witnesses PairGraphPrepared36.destinations = true :=
  pairClosureIndexedWitnessBool_of_checked_parts smallPairA_36 smallPairB_36
    PairGraphPrepared36.anchorRoot (10^1100) smallPairClosure_36
    PairGraphPrepared36.witnesses PairGraphPrepared36.destinations
    PairGraphPrepared36.indexed_coverage_checked original_witnesses_checked

end D1Bound5.PairLightClosurePrepared36
end

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared36

theorem PairGraphPrepared36.indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_36 smallPairB_36 anchorRoot
      (10^1100) smallPairClosure_36 witnesses destinations = true := by
  exact PairLightClosurePrepared36.original_indexed_checked

theorem _root_.solution :
    pairClosureBool smallPairA_36 smallPairB_36
      (10^1100) smallPairClosure_36 = true :=
  pairClosureBool_of_indexed_witness_checked (by decide) smallPairA_36 smallPairB_36 anchorRoot
    (10^1100) smallPairClosure_36 witnesses destinations PairGraphPrepared36.indexed_checked

end D1Bound5
end

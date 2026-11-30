-- Prove2me | solution 1 for D1Bound5.smallPairClosure_8_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:34:31.263254+00:00
-- url     : https://prove2.me/submissions/2111d869-6d1b-4042-aec6-bd722fa33826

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
import Definitions.hex_88.hex_36.Def_D1Bound5_SmallPairGraphInputs8_Definitions_001
import Definitions.hex_2d.hex_59.Def_D1Bound5_SmallPairGraphInputs8_Definitions_002
import Definitions.hex_80.hex_35.Def_D1Bound5_SmallPairGraphWitnessData8_Definitions_001
import Definitions.hex_6e.hex_f9.Def_D1Bound5_SmallPairGraphWitnessData8_Definitions_003
import Definitions.hex_b1.hex_69.Def_D1Bound5_SmallPairPureClosureData8Destinations_Definitions
import Definitions.hex_11.hex_16.Def_D1Bound5_SmallPairPureClosureData8_Definitions
import Theorems.hex_04.hex_f6.Thm_D1Bound5_PairGraphPrepared8_indexed_coverage_checked
import Theorems.hex_aa.hex_a1.Thm_D1Bound5_PairLightClosurePrepared8_original_witnesses_checked
import Theorems.hex_72.hex_ad.Thm_D1Bound5_pairClosureBool_of_indexed_witness_checked
import Theorems.hex_30.hex_35.Thm_D1Bound5_pairClosureIndexedWitnessBool_of_checked_parts

section
namespace D1Bound5.PairLightClosurePrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0










theorem original_indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_8 smallPairB_8 PairGraphPrepared8.anchorRoot
      (10^1100) smallPairClosure_8 PairGraphPrepared8.witnesses PairGraphPrepared8.destinations = true :=
  pairClosureIndexedWitnessBool_of_checked_parts smallPairA_8 smallPairB_8
    PairGraphPrepared8.anchorRoot (10^1100) smallPairClosure_8
    PairGraphPrepared8.witnesses PairGraphPrepared8.destinations
    PairGraphPrepared8.indexed_coverage_checked original_witnesses_checked

end D1Bound5.PairLightClosurePrepared8
end

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared8

theorem PairGraphPrepared8.indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_8 smallPairB_8 anchorRoot
      (10^1100) smallPairClosure_8 witnesses destinations = true := by
  exact PairLightClosurePrepared8.original_indexed_checked

theorem _root_.solution :
    pairClosureBool smallPairA_8 smallPairB_8
      (10^1100) smallPairClosure_8 = true :=
  pairClosureBool_of_indexed_witness_checked (by decide) smallPairA_8 smallPairB_8 anchorRoot
    (10^1100) smallPairClosure_8 witnesses destinations PairGraphPrepared8.indexed_checked

end D1Bound5
end

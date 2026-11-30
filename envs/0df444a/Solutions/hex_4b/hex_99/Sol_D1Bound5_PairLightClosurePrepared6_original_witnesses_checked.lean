-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared6.original_witnesses_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:48:59.621542+00:00
-- url     : https://prove2.me/submissions/624bbba5-1510-46cc-8e15-9629212289cd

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
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_11.hex_23.Def_D1Bound5_PairLightArithmeticBridge_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_9e.hex_ac.Def_D1Bound5_PairLightClosureBridge_Definitions
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_a7.hex_46.Def_D1Bound5_SmallPairGraphInputs6_Definitions_001
import Definitions.hex_b2.hex_5c.Def_D1Bound5_SmallPairGraphInputs6_Definitions_002
import Definitions.hex_65.hex_ab.Def_D1Bound5_SmallPairGraphWitnessData6_Definitions_001
import Definitions.hex_13.hex_42.Def_D1Bound5_SmallPairGraphWitnessData6_Definitions_003
import Definitions.hex_ce.hex_b2.Def_D1Bound5_SmallPairPureClosureData6Destinations_Definitions
import Definitions.hex_c6.hex_69.Def_D1Bound5_SmallPairPureClosureData6Vertices_Definitions
import Definitions.hex_6e.hex_c0.Def_D1Bound5_SmallPairPureClosureData6_Definitions
import Theorems.hex_c4.hex_53.Thm_D1Bound5_PairLightClosurePrepared6_all_checked
import Theorems.hex_9c.hex_55.Thm_D1Bound5_pairLightIndexedWitnessesCheckedBool_eq

section
namespace D1Bound5.PairLightClosurePrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem a_eq : a = pairLightCoordinates smallPairA_6 := by rfl
theorem b_eq : b = pairLightCoordinates smallPairB_6 := by rfl
theorem anchorRoot_eq : anchorRoot = pairLightCoordinates PairGraphPrepared6.anchorRoot := by rfl
theorem vertices_eq : vertices = smallPairClosure_6.map pairLightCoordinates := by rfl
theorem witnesses_eq : witnesses = PairGraphPrepared6.witnesses.map pairLightRootWitnessCoordinates := by rfl
theorem destinations_eq : destinations = PairGraphPrepared6.destinations := by rfl

theorem _root_.solution :
    pairIndexedWitnessesCheckedBool smallPairA_6 smallPairB_6 PairGraphPrepared6.anchorRoot
      (10^1100) smallPairClosure_6 PairGraphPrepared6.witnesses PairGraphPrepared6.destinations = true := by
  have hcheck : pairLightIndexedWitnessesCheckedBool 0 1
      (pairLightCoordinates smallPairA_6) (pairLightCoordinates smallPairB_6)
      (pairLightCoordinates PairGraphPrepared6.anchorRoot) (10^1100)
      (smallPairClosure_6.map pairLightCoordinates)
      (PairGraphPrepared6.witnesses.map pairLightRootWitnessCoordinates) PairGraphPrepared6.destinations = true := by
    rw [← a_eq, ← b_eq, ← anchorRoot_eq, ← vertices_eq, ← witnesses_eq, ← destinations_eq]
    exact all_checked
  exact (pairLightIndexedWitnessesCheckedBool_eq smallPairA_6 smallPairB_6
    PairGraphPrepared6.anchorRoot (10^1100) smallPairClosure_6
    PairGraphPrepared6.witnesses PairGraphPrepared6.destinations).symm.trans hcheck



end D1Bound5.PairLightClosurePrepared6
end

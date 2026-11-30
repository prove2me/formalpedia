-- Prove2me | solution 1 for D1Bound5.PairLightRightPilot34.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:28:00.80909+00:00
-- url     : https://prove2.me/submissions/2c846845-b8fc-4233-a522-224a2b5d4853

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
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9a.hex_15.Def_D1Bound5_PairBipartiteCheck_Definitions
import Definitions.hex_d9.hex_3b.Def_D1Bound5_PairCachedResidues_Definitions
import Definitions.hex_11.hex_23.Def_D1Bound5_PairLightArithmeticBridge_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_a2.hex_87.Def_D1Bound5_SmallPairGraphInputs34_Definitions_003
import Definitions.hex_61.hex_96.Def_D1Bound5_SmallPairGraphInputs34_Definitions_004
import Definitions.hex_6d.hex_ea.Def_D1Bound5_SmallPairLightRightData34_Definitions_001
import Definitions.hex_48.hex_7f.Def_D1Bound5_SmallPairLightRightData34_Definitions_002
import Definitions.hex_83.hex_17.Def_D1Bound5_SmallPairLiteralCachedData34_Definitions_002
import Definitions.hex_4f.hex_73.Def_D1Bound5_SmallPairSelectedData34_Definitions
import Definitions.hex_7b.hex_e7.Def_D1Bound5_SmallPairSieve_1_2_Definitions
import Theorems.hex_23.hex_f2.Thm_D1Bound5_PairLightRightPilot34_rightVertices_eq
import Theorems.hex_8a.hex_ad.Thm_D1Bound5_PairLightRightPilot34_right_certificate_checked
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightRightPilot34
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- All masks and their order are the original sieve. -/
theorem sieve_eq : sieve = smallPairSieve_1_2 := by
  rfl



/-- Every original cached coordinate and supplied signature is retained. -/
theorem rightCached_eq :
    rightCached = PairLiteralPilot34.rightCached.map pairLightCachedCoordinates := by
  rfl

/-- Packed words and sparse floor witnesses are unchanged. -/
theorem rightRows_eq : rightRows = PairSelectedPilot34.rightRows := by
  rfl

/-- Exactly the original right independent-class assertion, obtained only after
the four concrete data equalities and the unconditional checker bridge. -/
theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_2
      (pairSplitByMask smallPairLarge_34 PairGraphPrepared34.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_2
    (pairSplitByMask smallPairLarge_34 PairGraphPrepared34.colors).2
    PairLiteralPilot34.rightCached PairSelectedPilot34.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightRightPilot34
end

-- Prove2me | solution 1 for D1Bound5.PairLightPrepared47.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:15:56.735928+00:00
-- url     : https://prove2.me/submissions/c14fb14b-8982-42ab-89ea-8471e5b9164a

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
import Definitions.hex_9a.hex_15.Def_D1Bound5_PairBipartiteCheck_Definitions
import Definitions.hex_d9.hex_3b.Def_D1Bound5_PairCachedResidues_Definitions
import Definitions.hex_11.hex_23.Def_D1Bound5_PairLightArithmeticBridge_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_e2.hex_75.Def_D1Bound5_SmallPairGraphInputs47_Definitions_002
import Definitions.hex_52.hex_1a.Def_D1Bound5_SmallPairLightData47_Definitions_001
import Definitions.hex_bb.hex_7c.Def_D1Bound5_SmallPairLightData47_Definitions_003
import Definitions.hex_d4.hex_92.Def_D1Bound5_SmallPairLightData47_Definitions_004
import Definitions.hex_41.hex_82.Def_D1Bound5_SmallPairRawSelectedData47_Definitions_002
import Definitions.hex_64.hex_17.Def_D1Bound5_SmallPairSieve_1_6_Definitions
import Theorems.hex_8e.hex_e8.Thm_D1Bound5_PairLightPrepared47_rightVertices_eq
import Theorems.hex_f6.hex_cb.Thm_D1Bound5_PairLightPrepared47_right_coverage_checked
import Theorems.hex_d7.hex_43.Thm_D1Bound5_PairLightPrepared47_right_independent_checked
import Theorems.hex_42.hex_bd.Thm_D1Bound5_PairLightPrepared47_right_signatures_checked
import Theorems.hex_52.hex_00.Thm_D1Bound5_PairLightPrepared47_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared47
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 6 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared47
end

section
namespace D1Bound5.PairLightPrepared47
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared47.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared47.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_6 (pairSplitByMask smallPairLarge_47 PairGraphPrepared47.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_6
    (pairSplitByMask smallPairLarge_47 PairGraphPrepared47.colors).2 PairSelectedPrepared47.rightCached PairSelectedPrepared47.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared47
end

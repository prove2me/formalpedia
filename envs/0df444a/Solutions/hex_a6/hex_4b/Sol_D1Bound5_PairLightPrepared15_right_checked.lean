-- Prove2me | solution 1 for D1Bound5.PairLightPrepared15.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:21:29.395968+00:00
-- url     : https://prove2.me/submissions/10bf9d1a-8c6e-4127-9d64-44604839d756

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
import Definitions.hex_cf.hex_02.Def_D1Bound5_SmallPairGraphInputs15_Definitions_003
import Definitions.hex_2c.hex_a0.Def_D1Bound5_SmallPairGraphInputs15_Definitions_004
import Definitions.hex_ff.hex_be.Def_D1Bound5_SmallPairLightData15RightCached_Definitions
import Definitions.hex_62.hex_b6.Def_D1Bound5_SmallPairLightData15RightRows_Definitions
import Definitions.hex_8a.hex_96.Def_D1Bound5_SmallPairLightData15RightVertices_Definitions
import Definitions.hex_bc.hex_30.Def_D1Bound5_SmallPairLightData15Sieve_Definitions
import Definitions.hex_42.hex_7e.Def_D1Bound5_SmallPairRawSelectedData15RightCached_Definitions
import Definitions.hex_20.hex_28.Def_D1Bound5_SmallPairRawSelectedData15RightRows_Definitions
import Definitions.hex_46.hex_9c.Def_D1Bound5_SmallPairSieve_0_2_Definitions
import Theorems.hex_6b.hex_61.Thm_D1Bound5_PairLightAdaptivePrepared15_right_coverage_checked
import Theorems.hex_29.hex_ad.Thm_D1Bound5_PairLightAdaptivePrepared15_right_signatures_checked
import Theorems.hex_37.hex_00.Thm_D1Bound5_PairLightPrepared15_rightVertices_eq
import Theorems.hex_9c.hex_45.Thm_D1Bound5_PairLightPrepared15_right_coverage_checked
import Theorems.hex_a9.hex_3c.Thm_D1Bound5_PairLightPrepared15_right_independent_checked
import Theorems.hex_3d.hex_48.Thm_D1Bound5_PairLightPrepared15_right_signatures_checked
import Theorems.hex_c0.hex_e3.Thm_D1Bound5_PairLightPrepared15_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 2 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared15
end

section
namespace D1Bound5.PairLightPrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared15.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared15.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_2 (pairSplitByMask smallPairLarge_15 PairGraphPrepared15.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_2
    (pairSplitByMask smallPairLarge_15 PairGraphPrepared15.colors).2 PairSelectedPrepared15.rightCached PairSelectedPrepared15.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared15
end

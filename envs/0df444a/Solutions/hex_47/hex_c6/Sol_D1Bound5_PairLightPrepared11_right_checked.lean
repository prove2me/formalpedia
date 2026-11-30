-- Prove2me | solution 1 for D1Bound5.PairLightPrepared11.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:26:14.230002+00:00
-- url     : https://prove2.me/submissions/5eb13dd6-517c-4673-8d14-f14db7860048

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
import Definitions.hex_98.hex_00.Def_D1Bound5_SmallPairGraphInputs11_Definitions_002
import Definitions.hex_b5.hex_5d.Def_D1Bound5_SmallPairLightData11Left_Definitions_001
import Definitions.hex_6e.hex_89.Def_D1Bound5_SmallPairLightData11RightRows_Definitions
import Definitions.hex_9b.hex_c8.Def_D1Bound5_SmallPairLightData11Right_Definitions_001
import Definitions.hex_2e.hex_41.Def_D1Bound5_SmallPairLightData11Right_Definitions_002
import Definitions.hex_98.hex_5e.Def_D1Bound5_SmallPairRawSelectedData11RightCached_Definitions
import Definitions.hex_8b.hex_16.Def_D1Bound5_SmallPairRawSelectedData11RightRows_Definitions
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions
import Theorems.hex_2f.hex_1a.Thm_D1Bound5_PairLightAdaptivePrepared11_right_coverage_checked
import Theorems.hex_ba.hex_a6.Thm_D1Bound5_PairLightAdaptivePrepared11_right_signatures_checked
import Theorems.hex_e4.hex_c9.Thm_D1Bound5_PairLightPrepared11_rightVertices_eq
import Theorems.hex_d6.hex_46.Thm_D1Bound5_PairLightPrepared11_right_coverage_checked
import Theorems.hex_ae.hex_dc.Thm_D1Bound5_PairLightPrepared11_right_independent_checked
import Theorems.hex_03.hex_f6.Thm_D1Bound5_PairLightPrepared11_right_signatures_checked
import Theorems.hex_f0.hex_46.Thm_D1Bound5_PairLightPrepared11_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared11
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 1 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared11
end

section
namespace D1Bound5.PairLightPrepared11
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared11.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared11.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_11 PairGraphPrepared11.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_1
    (pairSplitByMask smallPairLarge_11 PairGraphPrepared11.colors).2 PairSelectedPrepared11.rightCached PairSelectedPrepared11.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared11
end

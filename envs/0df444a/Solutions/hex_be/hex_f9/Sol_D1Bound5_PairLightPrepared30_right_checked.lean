-- Prove2me | solution 1 for D1Bound5.PairLightPrepared30.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:22:54.031902+00:00
-- url     : https://prove2.me/submissions/749eff87-db76-4929-b67e-bdf22438f7d7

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
import Definitions.hex_17.hex_51.Def_D1Bound5_SmallPairGraphInputs30_Definitions_003
import Definitions.hex_8e.hex_04.Def_D1Bound5_SmallPairGraphInputs30_Definitions_004
import Definitions.hex_a2.hex_80.Def_D1Bound5_SmallPairLightData30RightCached_Definitions
import Definitions.hex_55.hex_47.Def_D1Bound5_SmallPairLightData30RightRows_Definitions
import Definitions.hex_23.hex_41.Def_D1Bound5_SmallPairLightData30RightVertices_Definitions
import Definitions.hex_8a.hex_b6.Def_D1Bound5_SmallPairLightData30Sieve_Definitions
import Definitions.hex_12.hex_dd.Def_D1Bound5_SmallPairRawSelectedData30RightCached_Definitions
import Definitions.hex_ca.hex_0b.Def_D1Bound5_SmallPairRawSelectedData30RightRows_Definitions
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions
import Theorems.hex_65.hex_58.Thm_D1Bound5_PairLightAdaptivePrepared30_right_coverage_checked
import Theorems.hex_57.hex_3e.Thm_D1Bound5_PairLightAdaptivePrepared30_right_signatures_checked
import Theorems.hex_31.hex_4b.Thm_D1Bound5_PairLightPrepared30_rightVertices_eq
import Theorems.hex_c6.hex_35.Thm_D1Bound5_PairLightPrepared30_right_coverage_checked
import Theorems.hex_03.hex_e4.Thm_D1Bound5_PairLightPrepared30_right_independent_checked
import Theorems.hex_5c.hex_98.Thm_D1Bound5_PairLightPrepared30_right_signatures_checked
import Theorems.hex_1b.hex_16.Thm_D1Bound5_PairLightPrepared30_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared30
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 1 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared30
end

section
namespace D1Bound5.PairLightPrepared30
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared30.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared30.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_1 (pairSplitByMask smallPairLarge_30 PairGraphPrepared30.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_1
    (pairSplitByMask smallPairLarge_30 PairGraphPrepared30.colors).2 PairSelectedPrepared30.rightCached PairSelectedPrepared30.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared30
end

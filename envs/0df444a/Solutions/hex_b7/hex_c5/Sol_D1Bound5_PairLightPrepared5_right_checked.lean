-- Prove2me | solution 1 for D1Bound5.PairLightPrepared5.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:15:58.562709+00:00
-- url     : https://prove2.me/submissions/485f39cd-4150-4600-ac06-e6d7170d6884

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
import Definitions.hex_21.hex_ea.Def_D1Bound5_SmallPairGraphInputs5_Definitions_003
import Definitions.hex_3d.hex_b9.Def_D1Bound5_SmallPairGraphInputs5_Definitions_004
import Definitions.hex_7e.hex_ff.Def_D1Bound5_SmallPairLightData5RightCached_Definitions
import Definitions.hex_6b.hex_24.Def_D1Bound5_SmallPairLightData5RightRows_Definitions
import Definitions.hex_1c.hex_de.Def_D1Bound5_SmallPairLightData5RightVertices_Definitions
import Definitions.hex_3e.hex_c5.Def_D1Bound5_SmallPairLightData5Sieve_Definitions
import Definitions.hex_71.hex_d0.Def_D1Bound5_SmallPairRawSelectedData5RightCached_Definitions
import Definitions.hex_2e.hex_2a.Def_D1Bound5_SmallPairRawSelectedData5RightRows_Definitions
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions
import Theorems.hex_d3.hex_dd.Thm_D1Bound5_PairLightAdaptivePrepared5_right_coverage_checked
import Theorems.hex_ec.hex_c7.Thm_D1Bound5_PairLightAdaptivePrepared5_right_signatures_checked
import Theorems.hex_e7.hex_bc.Thm_D1Bound5_PairLightPrepared5_rightVertices_eq
import Theorems.hex_ff.hex_65.Thm_D1Bound5_PairLightPrepared5_right_coverage_checked
import Theorems.hex_71.hex_f0.Thm_D1Bound5_PairLightPrepared5_right_independent_checked
import Theorems.hex_67.hex_c9.Thm_D1Bound5_PairLightPrepared5_right_signatures_checked
import Theorems.hex_02.hex_94.Thm_D1Bound5_PairLightPrepared5_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared5
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 1 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared5
end

section
namespace D1Bound5.PairLightPrepared5
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared5.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared5.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_5 PairGraphPrepared5.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_1
    (pairSplitByMask smallPairLarge_5 PairGraphPrepared5.colors).2 PairSelectedPrepared5.rightCached PairSelectedPrepared5.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared5
end

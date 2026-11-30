-- Prove2me | solution 1 for D1Bound5.PairLightPrepared29.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:14:50.77665+00:00
-- url     : https://prove2.me/submissions/1be8f4e2-1433-4b6e-8711-b4edd780cb63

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
import Definitions.hex_58.hex_25.Def_D1Bound5_SmallPairGraphInputs29_Definitions_003
import Definitions.hex_42.hex_f7.Def_D1Bound5_SmallPairGraphInputs29_Definitions_004
import Definitions.hex_60.hex_45.Def_D1Bound5_SmallPairLightData29Left_Definitions_001
import Definitions.hex_42.hex_f3.Def_D1Bound5_SmallPairLightData29Left_Definitions_002
import Definitions.hex_96.hex_01.Def_D1Bound5_SmallPairLightData29Left_Definitions_003
import Definitions.hex_ed.hex_f0.Def_D1Bound5_SmallPairRawSelectedData29_Definitions_001
import Definitions.hex_e5.hex_46.Def_D1Bound5_SmallPairRawSelectedData29_Definitions_002
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions
import Theorems.hex_bd.hex_8f.Thm_D1Bound5_PairLightAdaptivePrepared29_left_coverage_checked
import Theorems.hex_25.hex_13.Thm_D1Bound5_PairLightAdaptivePrepared29_left_signatures_checked
import Theorems.hex_dd.hex_dd.Thm_D1Bound5_PairLightPrepared29_leftVertices_eq
import Theorems.hex_44.hex_51.Thm_D1Bound5_PairLightPrepared29_left_coverage_checked
import Theorems.hex_33.hex_57.Thm_D1Bound5_PairLightPrepared29_left_independent_checked
import Theorems.hex_d2.hex_ee.Thm_D1Bound5_PairLightPrepared29_left_signatures_checked
import Theorems.hex_b0.hex_65.Thm_D1Bound5_PairLightPrepared29_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared29
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 1 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared29
end

section
namespace D1Bound5.PairLightPrepared29
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared29.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared29.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_1 (pairSplitByMask smallPairLarge_29 PairGraphPrepared29.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_1
    (pairSplitByMask smallPairLarge_29 PairGraphPrepared29.colors).1 PairSelectedPrepared29.leftCached PairSelectedPrepared29.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared29
end

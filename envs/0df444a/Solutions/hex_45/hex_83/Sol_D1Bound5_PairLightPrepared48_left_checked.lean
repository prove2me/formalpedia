-- Prove2me | solution 1 for D1Bound5.PairLightPrepared48.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:22:48.418643+00:00
-- url     : https://prove2.me/submissions/17b9807f-cd42-4973-aba2-d16fa7b8d576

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
import Definitions.hex_77.hex_f3.Def_D1Bound5_SmallPairGraphInputs48_Definitions_002
import Definitions.hex_2f.hex_09.Def_D1Bound5_SmallPairLightData48Left_Definitions_001
import Definitions.hex_64.hex_29.Def_D1Bound5_SmallPairLightData48Left_Definitions_002
import Definitions.hex_2d.hex_f6.Def_D1Bound5_SmallPairLightData48Left_Definitions_003
import Definitions.hex_8d.hex_90.Def_D1Bound5_SmallPairRawSelectedData48_Definitions_001
import Definitions.hex_c0.hex_27.Def_D1Bound5_SmallPairRawSelectedData48_Definitions_002
import Definitions.hex_67.hex_ce.Def_D1Bound5_SmallPairSieve_1_8_Definitions
import Theorems.hex_fa.hex_9c.Thm_D1Bound5_PairLightAdaptivePrepared48_left_coverage_checked
import Theorems.hex_51.hex_4e.Thm_D1Bound5_PairLightAdaptivePrepared48_left_signatures_checked
import Theorems.hex_2d.hex_1a.Thm_D1Bound5_PairLightPrepared48_leftVertices_eq
import Theorems.hex_b9.hex_a8.Thm_D1Bound5_PairLightPrepared48_left_coverage_checked
import Theorems.hex_2d.hex_4c.Thm_D1Bound5_PairLightPrepared48_left_independent_checked
import Theorems.hex_71.hex_ad.Thm_D1Bound5_PairLightPrepared48_left_signatures_checked
import Theorems.hex_d6.hex_45.Thm_D1Bound5_PairLightPrepared48_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared48
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 8 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared48
end

section
namespace D1Bound5.PairLightPrepared48
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared48.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared48.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_8 (pairSplitByMask smallPairLarge_48 PairGraphPrepared48.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_8
    (pairSplitByMask smallPairLarge_48 PairGraphPrepared48.colors).1 PairSelectedPrepared48.leftCached PairSelectedPrepared48.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared48
end

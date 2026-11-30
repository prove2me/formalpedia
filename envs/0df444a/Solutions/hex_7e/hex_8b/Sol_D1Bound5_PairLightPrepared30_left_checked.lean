-- Prove2me | solution 1 for D1Bound5.PairLightPrepared30.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:37:38.001995+00:00
-- url     : https://prove2.me/submissions/cb726551-c160-41f4-9df9-c7ab711da2f4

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
import Definitions.hex_d1.hex_2f.Def_D1Bound5_SmallPairLightData30LeftCached_Definitions
import Definitions.hex_ce.hex_e6.Def_D1Bound5_SmallPairLightData30LeftRows_Definitions
import Definitions.hex_b8.hex_d6.Def_D1Bound5_SmallPairLightData30LeftVertices_Definitions
import Definitions.hex_8a.hex_b6.Def_D1Bound5_SmallPairLightData30Sieve_Definitions
import Definitions.hex_09.hex_f3.Def_D1Bound5_SmallPairRawSelectedData30LeftCached_Definitions
import Definitions.hex_e4.hex_82.Def_D1Bound5_SmallPairRawSelectedData30LeftRows_Definitions
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions
import Theorems.hex_c5.hex_b2.Thm_D1Bound5_PairLightAdaptivePrepared30_left_coverage_checked
import Theorems.hex_bf.hex_fc.Thm_D1Bound5_PairLightAdaptivePrepared30_left_signatures_checked
import Theorems.hex_11.hex_e7.Thm_D1Bound5_PairLightPrepared30_leftVertices_eq
import Theorems.hex_21.hex_cb.Thm_D1Bound5_PairLightPrepared30_left_coverage_checked
import Theorems.hex_29.hex_62.Thm_D1Bound5_PairLightPrepared30_left_independent_checked
import Theorems.hex_e8.hex_21.Thm_D1Bound5_PairLightPrepared30_left_signatures_checked
import Theorems.hex_1b.hex_16.Thm_D1Bound5_PairLightPrepared30_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared30
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 1 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared30
end

section
namespace D1Bound5.PairLightPrepared30
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared30.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared30.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_1 (pairSplitByMask smallPairLarge_30 PairGraphPrepared30.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_1
    (pairSplitByMask smallPairLarge_30 PairGraphPrepared30.colors).1 PairSelectedPrepared30.leftCached PairSelectedPrepared30.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared30
end

-- Prove2me | solution 1 for D1Bound5.PairLightPrepared11.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:14:55.939317+00:00
-- url     : https://prove2.me/submissions/35c3d260-dca7-49b6-a1eb-d5d0392edddf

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
import Definitions.hex_5b.hex_cd.Def_D1Bound5_SmallPairLightData11LeftRows_Definitions
import Definitions.hex_b5.hex_5d.Def_D1Bound5_SmallPairLightData11Left_Definitions_001
import Definitions.hex_8b.hex_cd.Def_D1Bound5_SmallPairLightData11Left_Definitions_002
import Definitions.hex_ea.hex_ce.Def_D1Bound5_SmallPairRawSelectedData11LeftCached_Definitions
import Definitions.hex_2b.hex_c3.Def_D1Bound5_SmallPairRawSelectedData11LeftRows_Definitions
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions
import Theorems.hex_91.hex_3d.Thm_D1Bound5_PairLightAdaptivePrepared11_left_coverage_checked
import Theorems.hex_53.hex_68.Thm_D1Bound5_PairLightAdaptivePrepared11_left_signatures_checked
import Theorems.hex_ea.hex_6e.Thm_D1Bound5_PairLightPrepared11_leftVertices_eq
import Theorems.hex_a6.hex_b5.Thm_D1Bound5_PairLightPrepared11_left_coverage_checked
import Theorems.hex_d5.hex_63.Thm_D1Bound5_PairLightPrepared11_left_independent_checked
import Theorems.hex_aa.hex_ca.Thm_D1Bound5_PairLightPrepared11_left_signatures_checked
import Theorems.hex_f0.hex_46.Thm_D1Bound5_PairLightPrepared11_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared11
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 1 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared11
end

section
namespace D1Bound5.PairLightPrepared11
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared11.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared11.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_11 PairGraphPrepared11.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_1
    (pairSplitByMask smallPairLarge_11 PairGraphPrepared11.colors).1 PairSelectedPrepared11.leftCached PairSelectedPrepared11.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared11
end

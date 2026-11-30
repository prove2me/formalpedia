-- Prove2me | solution 1 for D1Bound5.PairLightPrepared36.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:28:04.658995+00:00
-- url     : https://prove2.me/submissions/d8b5d01d-1c5e-4060-af1d-518c8ab2e6e0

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
import Definitions.hex_aa.hex_a1.Def_D1Bound5_SmallPairGraphInputs36_Definitions_003
import Definitions.hex_21.hex_cd.Def_D1Bound5_SmallPairGraphInputs36_Definitions_004
import Definitions.hex_7b.hex_61.Def_D1Bound5_SmallPairLightData36LeftCached_Definitions
import Definitions.hex_ca.hex_d2.Def_D1Bound5_SmallPairLightData36LeftRows_Definitions
import Definitions.hex_22.hex_f4.Def_D1Bound5_SmallPairLightData36LeftVertices_Definitions
import Definitions.hex_db.hex_5a.Def_D1Bound5_SmallPairLightData36Sieve_Definitions
import Definitions.hex_17.hex_b2.Def_D1Bound5_SmallPairRawSelectedData36LeftCached_Definitions
import Definitions.hex_26.hex_e7.Def_D1Bound5_SmallPairRawSelectedData36LeftRows_Definitions
import Definitions.hex_7b.hex_e7.Def_D1Bound5_SmallPairSieve_1_2_Definitions
import Theorems.hex_3d.hex_90.Thm_D1Bound5_PairLightAdaptivePrepared36_left_coverage_checked
import Theorems.hex_98.hex_a1.Thm_D1Bound5_PairLightAdaptivePrepared36_left_signatures_checked
import Theorems.hex_a4.hex_a5.Thm_D1Bound5_PairLightPrepared36_leftVertices_eq
import Theorems.hex_7b.hex_10.Thm_D1Bound5_PairLightPrepared36_left_coverage_checked
import Theorems.hex_ff.hex_e6.Thm_D1Bound5_PairLightPrepared36_left_independent_checked
import Theorems.hex_bf.hex_d1.Thm_D1Bound5_PairLightPrepared36_left_signatures_checked
import Theorems.hex_83.hex_f5.Thm_D1Bound5_PairLightPrepared36_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 2 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared36
end

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared36.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared36.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_2 (pairSplitByMask smallPairLarge_36 PairGraphPrepared36.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_2
    (pairSplitByMask smallPairLarge_36 PairGraphPrepared36.colors).1 PairSelectedPrepared36.leftCached PairSelectedPrepared36.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared36
end

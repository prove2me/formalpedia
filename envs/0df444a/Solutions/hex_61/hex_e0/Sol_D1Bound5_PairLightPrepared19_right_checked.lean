-- Prove2me | solution 1 for D1Bound5.PairLightPrepared19.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:30:39.22738+00:00
-- url     : https://prove2.me/submissions/d8b79bf1-1ee9-4e8f-87e6-ed0ee898b9e3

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
import Definitions.hex_87.hex_4b.Def_D1Bound5_SmallPairGraphInputs19_Definitions_003
import Definitions.hex_c5.hex_db.Def_D1Bound5_SmallPairGraphInputs19_Definitions_004
import Definitions.hex_c7.hex_7d.Def_D1Bound5_SmallPairLightData19RightCached_Definitions
import Definitions.hex_a6.hex_f1.Def_D1Bound5_SmallPairLightData19RightRows_Definitions
import Definitions.hex_c3.hex_93.Def_D1Bound5_SmallPairLightData19RightVertices_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions
import Definitions.hex_03.hex_6d.Def_D1Bound5_SmallPairRawSelectedData19RightCached_Definitions
import Definitions.hex_aa.hex_8c.Def_D1Bound5_SmallPairRawSelectedData19RightRows_Definitions
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions
import Theorems.hex_84.hex_bf.Thm_D1Bound5_PairLightAdaptivePrepared19_right_coverage_checked
import Theorems.hex_a5.hex_bb.Thm_D1Bound5_PairLightAdaptivePrepared19_right_signatures_checked
import Theorems.hex_08.hex_59.Thm_D1Bound5_PairLightPrepared19_rightVertices_eq
import Theorems.hex_3a.hex_03.Thm_D1Bound5_PairLightPrepared19_right_coverage_checked
import Theorems.hex_05.hex_fc.Thm_D1Bound5_PairLightPrepared19_right_independent_checked
import Theorems.hex_6b.hex_f9.Thm_D1Bound5_PairLightPrepared19_right_signatures_checked
import Theorems.hex_ac.hex_2a.Thm_D1Bound5_PairLightPrepared19_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared19
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 1 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared19
end

section
namespace D1Bound5.PairLightPrepared19
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared19.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared19.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_1 (pairSplitByMask smallPairLarge_19 PairGraphPrepared19.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_1
    (pairSplitByMask smallPairLarge_19 PairGraphPrepared19.colors).2 PairSelectedPrepared19.rightCached PairSelectedPrepared19.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared19
end

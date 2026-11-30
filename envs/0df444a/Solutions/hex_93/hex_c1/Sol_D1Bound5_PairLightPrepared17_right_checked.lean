-- Prove2me | solution 1 for D1Bound5.PairLightPrepared17.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:14:52.457382+00:00
-- url     : https://prove2.me/submissions/d61311ae-1cd3-48de-b637-746651751dba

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
import Definitions.hex_06.hex_19.Def_D1Bound5_SmallPairGraphInputs17_Definitions_002
import Definitions.hex_d5.hex_b1.Def_D1Bound5_SmallPairLightData17_Definitions_001
import Definitions.hex_81.hex_4b.Def_D1Bound5_SmallPairLightData17_Definitions_004
import Definitions.hex_c0.hex_4f.Def_D1Bound5_SmallPairLightData17_Definitions_005
import Definitions.hex_da.hex_c0.Def_D1Bound5_SmallPairLightData17_Definitions_006
import Definitions.hex_06.hex_40.Def_D1Bound5_SmallPairRawSelectedData17_Definitions_003
import Definitions.hex_38.hex_2d.Def_D1Bound5_SmallPairRawSelectedData17_Definitions_004
import Definitions.hex_46.hex_9c.Def_D1Bound5_SmallPairSieve_0_2_Definitions
import Theorems.hex_42.hex_01.Thm_D1Bound5_PairLightAdaptivePrepared17_right_coverage_checked
import Theorems.hex_e1.hex_01.Thm_D1Bound5_PairLightAdaptivePrepared17_right_signatures_checked
import Theorems.hex_a7.hex_5c.Thm_D1Bound5_PairLightPrepared17_rightVertices_eq
import Theorems.hex_d8.hex_d2.Thm_D1Bound5_PairLightPrepared17_right_coverage_checked
import Theorems.hex_3a.hex_5f.Thm_D1Bound5_PairLightPrepared17_right_independent_checked
import Theorems.hex_8f.hex_10.Thm_D1Bound5_PairLightPrepared17_right_signatures_checked
import Theorems.hex_e5.hex_a3.Thm_D1Bound5_PairLightPrepared17_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared17
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 2 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared17
end

section
namespace D1Bound5.PairLightPrepared17
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared17.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared17.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_2 (pairSplitByMask smallPairLarge_17 PairGraphPrepared17.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_2
    (pairSplitByMask smallPairLarge_17 PairGraphPrepared17.colors).2 PairSelectedPrepared17.rightCached PairSelectedPrepared17.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared17
end

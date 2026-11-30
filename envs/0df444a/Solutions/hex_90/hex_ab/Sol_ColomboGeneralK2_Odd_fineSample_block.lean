-- Prove2me | solution 1 for ColomboGeneralK2.Odd.fineSample_block
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:23.320253+00:00
-- url     : https://prove2.me/submissions/a19ff328-998a-4ea4-ab0d-70274132a6ee

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Theorems.hex_33.hex_9a.Thm_ColomboGeneralK2_Odd_knotAt_eq_of_between
import Theorems.hex_05.hex_6f.Thm_ColomboGeneralK2_Odd_knotAt_gt_of_ge_add
import Theorems.hex_e9.hex_db.Thm_ColomboGeneralK2_Odd_knotAt_lt_of_lt_insertPos
import Theorems.hex_b2.hex_4b.Thm_ColomboGeneralK2_Odd_fineKnotVector_mono
import Theorems.hex_cc.hex_a5.Thm_ColomboGeneralK2_Odd_insertPos_fineKnotVector
import Theorems.hex_97.hex_06.Thm_ColomboGeneralK2_Odd_eqCount_fineKnotVector
import Theorems.hex_13.hex_6e.Thm_ColomboGeneralK2_Odd_fineSampleAnchor_lt_length
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.knotAt_ge
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splineOn_succ
attribute [local simp] ColomboGeneralK2.Odd.splineOn_zero
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    [instN : NeZero (4 * m - 2 + 2 * m * (m - 1))]
    (hx : StrictMono x) (hinside : SamplesInsideAnchors D x) (r : Fin (2 * m)) :
    (∀ j, fineSampleAnchor D x r ≤ j → j < fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) →
      knotAt (fineKnotVector D x) j = x r) ∧
    (0 < fineSampleAnchor D x r → knotAt (fineKnotVector D x) (fineSampleAnchor D x r - 1) < x r) ∧
    (fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) < 4 * m - 2 + 2 * m * (m - 1) →
      x r < knotAt (fineKnotVector D x) (fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1))) := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  letI : NeZero (4 * m - 2 + 2 * m * (m - 1)) := ⟨by have hm := D.hm; omega⟩
  have hp := insertPos_fineKnotVector D x hx r
  have hq := eqCount_fineKnotVector D x hx r
  have hleN := fineSampleAnchor_lt_length D x hx hinside r
  have hmono := fineKnotVector_mono D x
  constructor
  · intro j hj1 hj2
    have hj' : j < insertPos (fineKnotVector D x) (x r) + eqCount (fineKnotVector D x) (x r) := by
      rw [hp, hq]
      omega
    have hj1' : insertPos (fineKnotVector D x) (x r) ≤ j := by
      rw [hp]
      exact hj1
    have hjn : j < 4 * m - 2 + 2 * m * (m - 1) := by
      have hle' : insertPos (fineKnotVector D x) (x r) + eqCount (fineKnotVector D x) (x r) ≤
          4 * m - 2 + 2 * m * (m - 1) - 1 := by
        rw [hp, hq]
        simpa [Nat.add_assoc] using hleN
      omega
    exact knotAt_eq_of_between hmono (x r) hj1' hj' hjn
  · constructor
    · intro hp0
      have hlt : fineSampleAnchor D x r - 1 < insertPos (fineKnotVector D x) (x r) := by
        rw [hp]
        exact Nat.sub_one_lt (Nat.ne_of_gt hp0)
      have hjn : fineSampleAnchor D x r - 1 < 4 * m - 2 + 2 * m * (m - 1) := by
        have hle' : fineSampleAnchor D x r ≤ 4 * m - 2 + 2 * m * (m - 1) - 1 := by omega
        omega
      exact knotAt_lt_of_lt_insertPos hmono (x r) hjn hlt
    · intro hgt
      have hb : fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) ≤
          4 * m - 2 + 2 * m * (m - 1) - 1 := hleN
      have hpq : insertPos (fineKnotVector D x) (x r) + eqCount (fineKnotVector D x) (x r) ≤
          fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) := by
        rw [hp, hq]
        omega
      exact knotAt_gt_of_ge_add hmono (x r) hgt hpq
end ColomboGeneralK2.Odd

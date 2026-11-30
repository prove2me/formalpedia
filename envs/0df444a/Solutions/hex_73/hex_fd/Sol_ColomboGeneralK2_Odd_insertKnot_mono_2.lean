-- Prove2me | solution 2 for ColomboGeneralK2.Odd.insertKnot_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:47.033894+00:00
-- url     : https://prove2.me/submissions/3717c235-4177-48b8-8362-096fb38930e1

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Theorems.hex_7f.hex_aa.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_lt
import Theorems.hex_a8.hex_4e.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_eq
import Theorems.hex_63.hex_64.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_gt
import Theorems.hex_e1.hex_79.Thm_ColomboGeneralK2_Odd_insertKnot_eq_knotAt
import Theorems.hex_90.hex_08.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_lt_tau
import Theorems.hex_73.hex_db.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_ge_tau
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
import Theorems.hex_b9.hex_1a.Thm_ColomboGeneralK2_Odd_knotAt_mono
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
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K) (τ : ℝ) :
    Monotone (insertKnot K τ) := by
  intro a b hab
  have habv : (a : Nat) ≤ (b : Nat) := Fin.le_iff_val_le_val.mp hab
  rw [insertKnot_eq_knotAt K τ a, insertKnot_eq_knotAt K τ b]
  have hav : (a : Nat) ≤ n := by omega
  have bv : (b : Nat) ≤ n := by omega
  by_cases hb : (b : Nat) < insertPos K τ
  · have ha : (a : Nat) < insertPos K τ := by omega
    rw [knotAt_insertKnot_lt K τ ha, knotAt_insertKnot_lt K τ hb]
    exact knotAt_mono hK (Fin.le_iff_val_le_val.mp hab)
  · have hbp : insertPos K τ ≤ (b : Nat) := le_of_not_gt hb
    by_cases ha : (a : Nat) < insertPos K τ
    · have hlt : knotAt (insertKnot K τ) (a : Nat) < τ := knotAt_insertKnot_lt_tau hK τ ha
      have hge : τ ≤ knotAt (insertKnot K τ) (b : Nat) := knotAt_insertKnot_ge_tau hK τ hbp bv
      exact le_trans hlt.le hge
    · have hap : insertPos K τ ≤ (a : Nat) := le_of_not_gt ha
      by_cases hae : (a : Nat) = insertPos K τ
      · rw [hae, knotAt_insertKnot_eq]
        exact knotAt_insertKnot_ge_tau hK τ hbp bv
      · have hagt : insertPos K τ < (a : Nat) := by omega
        rw [knotAt_insertKnot_gt K τ hagt hav]
        have hbgt : insertPos K τ < (b : Nat) := lt_of_lt_of_le hagt (Fin.le_iff_val_le_val.mp hab)
        rw [knotAt_insertKnot_gt K τ hbgt bv]
        have ham : (a : Nat) - 1 < n := by omega
        have hbm : (b : Nat) - 1 < n := by omega
        rw [knotAt_lt K ((a : Nat) - 1) ham, knotAt_lt K ((b : Nat) - 1) hbm]
        have hle : (⟨(a : Nat) - 1, ham⟩ : Fin n) ≤ ⟨(b : Nat) - 1, hbm⟩ := by
          apply Fin.le_iff_val_le_val.mpr
          simpa using (Nat.sub_le_sub_right habv 1)
        exact hK hle
end ColomboGeneralK2.Odd

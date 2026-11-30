-- Prove2me | solution 1 for ColomboGeneralK2.Odd.boehm_E3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:24.706075+00:00
-- url     : https://prove2.me/submissions/17b1683c-0cc5-4ebf-80fd-fd157367ef40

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
import Theorems.hex_9b.hex_e1.Thm_ColomboGeneralK2_Odd_insertPos_ge_of_le
import Theorems.hex_7f.hex_aa.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_lt
import Theorems.hex_a8.hex_4e.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_eq
import Theorems.hex_63.hex_64.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_gt
import Theorems.hex_b5.hex_a2.Thm_ColomboGeneralK2_Odd_bCoeff_of_lt
import Theorems.hex_9e.hex_23.Thm_ColomboGeneralK2_Odd_bCoeff_of_ge
import Theorems.hex_ca.hex_af.Thm_ColomboGeneralK2_Odd_bCoeff_of_band
import Theorems.hex_cd.hex_f1.Thm_ColomboGeneralK2_Odd_wRK_insertKnot_shift
import Theorems.hex_5e.hex_cf.Thm_ColomboGeneralK2_Odd_wRK_eq_ratio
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
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K) (τ : ℝ)
    (i k : Nat) (x : ℝ) (hbound : i + k + 3 ≤ n) :
    wRK K i k x * bCoeff K τ (i + 1) k =
      bCoeff K τ i (k + 1) * wRK (insertKnot K τ) (i + 1) k x := by
  by_cases h_id : i + k + 2 < insertPos K τ
  · have hb : bCoeff K τ (i + 1) k = 0 := bCoeff_of_lt K τ (i + 1) k (by omega)
    have hb1 : bCoeff K τ i (k + 1) = 0 := bCoeff_of_lt K τ i (k + 1) h_id
    rw [hb, hb1, mul_zero, zero_mul]
  · by_cases h_sh : insertPos K τ ≤ i
    · have hb : bCoeff K τ (i + 1) k = 1 := bCoeff_of_ge K τ (i + 1) k (by omega)
      have hb1 : bCoeff K τ i (k + 1) = 1 := bCoeff_of_ge K τ i (k + 1) h_sh
      rw [hb, hb1, mul_one, one_mul]
      exact wRK_insertKnot_shift K τ x h_sh hbound
    · have hlt : i < insertPos K τ := by omega
      by_cases h_ip : i + 1 < insertPos K τ
      · have hnot1 : ¬ i + k + 2 < insertPos K τ := by omega
        have hnot2 : ¬ i + 1 + k + 1 < insertPos K τ := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h_id
        rw [wRK_eq_ratio K i k x, wRK_eq_ratio (insertKnot K τ) (i + 1) k x,
          bCoeff_of_band K τ (i + 1) k hnot2 h_ip,
          bCoeff_of_band K τ i (k + 1) hnot1 hlt]
        rw [show i + (k + 1) + 2 = i + k + 3 by omega,
          show (i + 1) + k + 2 = i + k + 3 by omega]
        have hg : insertPos K τ < i + k + 3 := by omega
        have hgt := knotAt_insertKnot_gt K τ hg (by omega)
        have hidx : (i + k + 3) - 1 = i + k + 2 := by omega
        rw [hidx] at hgt
        rw [hgt]
        rw [knotAt_insertKnot_lt K τ h_ip]
        ring
      · have hip : i + 1 = insertPos K τ := by omega
        have hKi1p : knotAt (insertKnot K τ) (i + 1) = τ := by
          rw [hip, knotAt_insertKnot_eq]
        by_cases hz : knotAt K (i + k + 2) = τ
        · have hKi1 : knotAt K (i + 1) = τ := by
            have hle : knotAt K (i + 1) ≤ τ := by
              have hmono := knotAt_mono hK (show i + 1 ≤ i + k + 2 by omega)
              simpa [hz] using hmono
            have hge : τ ≤ knotAt K (i + 1) := by
              have hin : i + 1 < n := by omega
              rw [knotAt_lt K (i + 1) hin]
              exact insertPos_ge_of_le hK τ (i := ⟨i + 1, hin⟩) (le_of_eq hip.symm)
            exact le_antisymm hle hge
          have hw : wRK K i k x = 0 := by
            rw [wRK_eq_ratio]
            rw [hz, hKi1]
            simp
          have hb : bCoeff K τ (i + 1) k = 1 := bCoeff_of_ge K τ (i + 1) k (by omega)
          have hb1 : bCoeff K τ i (k + 1) = 0 := by
            rw [bCoeff_of_band K τ i (k + 1) (by omega) hlt]
            rw [show i + (k + 1) + 2 = i + k + 3 by omega]
            have hg : insertPos K τ < i + k + 3 := by rw [← hip]; omega
            have hgt := knotAt_insertKnot_gt K τ hg (by omega)
            have hidx : (i + k + 3) - 1 = i + k + 2 := by omega
            rw [hidx] at hgt
            rw [hgt, hKi1p, hz]
            simp
          rw [hw, hb, hb1, zero_mul, zero_mul]
        · have hden : knotAt K (i + k + 2) - τ ≠ 0 := sub_ne_zero.mpr hz
          have hb : bCoeff K τ (i + 1) k = 1 := bCoeff_of_ge K τ (i + 1) k (by omega)
          rw [hb, mul_one]
          rw [bCoeff_of_band K τ i (k + 1) (by omega) hlt]
          rw [show i + (k + 1) + 2 = i + k + 3 by omega]
          have hg : insertPos K τ < i + k + 3 := by rw [← hip]; omega
          have hgt := knotAt_insertKnot_gt K τ hg (by omega)
          have hidx : (i + k + 3) - 1 = i + k + 2 := by omega
          rw [hidx] at hgt
          rw [hgt, hKi1p]
          have hw : wRK K i k x = wRK (insertKnot K τ) (i + 1) k x := by
            unfold wRK
            have h1 : knotAt (insertKnot K τ) (i + 1 + k + 2) = knotAt K (i + k + 2) := by
              have hg1 : insertPos K τ < i + 1 + k + 2 := by rw [← hip]; omega
              have hgt1 := knotAt_insertKnot_gt K τ hg1 (by omega)
              have hidx1 : (i + 1 + k + 2) - 1 = i + k + 2 := by omega
              rw [hidx1] at hgt1
              exact hgt1
            have h2 : knotAt (insertKnot K τ) (i + 1 + 1) = knotAt K (i + 1) := by
              have hg2 : insertPos K τ < i + 1 + 1 := by rw [← hip]; omega
              have hgt2 := knotAt_insertKnot_gt K τ hg2 (by omega)
              have hidx2 : (i + 1 + 1) - 1 = i + 1 := by omega
              rw [hidx2] at hgt2
              exact hgt2
            simp [h1, h2]
          rw [hw]
          rw [div_self hden, one_mul]
end ColomboGeneralK2.Odd

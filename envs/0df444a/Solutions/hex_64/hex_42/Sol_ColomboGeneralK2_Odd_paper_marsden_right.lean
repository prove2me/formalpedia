-- Prove2me | solution 1 for ColomboGeneralK2.Odd.paper_marsden_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:08.146485+00:00
-- url     : https://prove2.me/submissions/4d046d32-4aea-44f8-98bd-d71f35299502

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_43.hex_71.Thm_ColomboGeneralK2_Odd_splineOn_support
import Theorems.hex_81.hex_49.Thm_ColomboGeneralK2_Odd_splineOn_leftEndpoint_zero
import Theorems.hex_b4.hex_73.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mono
import Theorems.hex_06.hex_14.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_u_neighbor
import Theorems.hex_c8.hex_f1.Thm_ColomboGeneralK2_Odd_openKnot_le_u_of_le
import Theorems.hex_08.hex_3c.Thm_ColomboGeneralK2_Odd_u_le_openKnot_of_le
import Theorems.hex_17.hex_cf.Thm_ColomboGeneralK2_Odd_paper_rightFactor_eq_zero
import Theorems.hex_d1.hex_24.Thm_ColomboGeneralK2_Odd_paper_marsden_identity
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_24.hex_c0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_beta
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
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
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
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.knotAt_ge
attribute [local simp] ColomboGeneralK2.Odd.splineOn_succ
attribute [local simp] ColomboGeneralK2.Odd.splineOn_zero

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m) (y : ℝ)
    (hy : D.leftAnchor < y ∧ y < D.rightAnchor) :
    truncPow (m - 2) (y - D.u j) =
      ∑ i : Fin (3 * m - 1),
        (if m - 1 + (D.beta j : Nat) ≤ (i : Nat) then
          ∏ h : Fin (m - 2), (D.openKnot (D.slideIndex i h) - D.u j)
        else 0) * paperBSpline D i y := by
  letI : NeZero (4 * m - 2) := ⟨by have hm' := D.hm; omega⟩
  have hfull := paper_marsden_identity D hm (D.u j) y hy
  have hflipped : (y - D.u j) ^ (m - 2) =
      ∑ i : Fin (3 * m - 1),
        (∏ h : Fin (m - 2), (D.openKnot (D.slideIndex i h) - D.u j)) * paperBSpline D i y := by
    calc
      (y - D.u j) ^ (m - 2)
          = (-1 : ℝ) ^ (m - 2) * (D.u j - y) ^ (m - 2) := by
            rw [show y - D.u j = -(D.u j - y) by ring]
            rw [neg_pow]
      _ = (-1 : ℝ) ^ (m - 2) * (∑ i : Fin (3 * m - 1),
            (∏ h : Fin (m - 2), (D.u j - D.openKnot (D.slideIndex i h))) *
              paperBSpline D i y) := by
            rw [hfull]
      _ = ∑ i : Fin (3 * m - 1),
          (∏ h : Fin (m - 2), (D.openKnot (D.slideIndex i h) - D.u j)) * paperBSpline D i y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hneg : (∏ h : Fin (m - 2), (D.openKnot (D.slideIndex i h) - D.u j)) =
            (-1 : ℝ) ^ (m - 2) * ∏ h : Fin (m - 2), (D.u j - D.openKnot (D.slideIndex i h)) := by
          rw [show (∏ h : Fin (m - 2), (D.openKnot (D.slideIndex i h) - D.u j)) =
              ∏ h : Fin (m - 2), -(D.u j - D.openKnot (D.slideIndex i h)) by
            apply Finset.prod_congr rfl
            intro h _
            ring]
          rw [Finset.prod_neg]
          simp
        rw [hneg]
        ring
  by_cases hu_y : D.u j < y
  · have htrunc : truncPow (m - 2) (y - D.u j) = (y - D.u j) ^ (m - 2) := by
      rw [truncPow_of_pos]
      exact sub_pos.mpr hu_y
    rw [htrunc, hflipped]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : m - 1 + (D.beta j : Nat) ≤ (i : Nat)
    · simp [hi]
    · by_cases hi2 : (D.beta j : Nat) < (i : Nat)
      · have hi2' : (i : Nat) ≤ (D.beta j : Nat) + (m - 2) := by omega
        have hzero := paper_rightFactor_eq_zero D hm j hi2 hi2'
        simp [hi, hzero]
      · have hN : paperBSpline D i y = 0 := by
          unfold paperBSpline
          by_contra hne
          have hs := splineOn_support D.openKnot_mono (i : Nat) (m - 2) y hne
          have hT : knotAt D.openKnot ((i : Nat) + (m - 2) + 1) ≤ D.u j := by
            have hlt : (i : Nat) + (m - 2) + 1 < 4 * m - 2 := by
              have hi' := i.isLt
              have hm' := D.hm
              omega
            have hle := openKnot_le_u_of_le D hm j (q := ⟨(i : Nat) + (m - 2) + 1, hlt⟩)
              (by omega : (i : Nat) + (m - 2) + 1 ≤ m - 1 + (D.beta j : Nat))
            simpa [knotAt, hlt, hle]
          exact (not_lt_of_ge (le_of_lt hu_y)) (lt_of_lt_of_le hs.2 hT)
        simp [hi, hN]
  · have htrunc : truncPow (m - 2) (y - D.u j) = 0 := by
      rw [truncPow_of_nonpos]
      exact sub_nonpos.mpr (le_of_not_gt hu_y)
    rw [htrunc]
    symm
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : m - 1 + (D.beta j : Nat) ≤ (i : Nat)
    · have hN : paperBSpline D i y = 0 := by
        unfold paperBSpline
        by_contra hne
        have hs := splineOn_support D.openKnot_mono (i : Nat) (m - 2) y hne
        by_cases hy_lt : y < D.u j
        · have hTi : D.u j ≤ knotAt D.openKnot (i : Nat) := by
            have hlt : (i : Nat) < 4 * m - 2 := by
              have hi' := i.isLt
              have hm' := D.hm
              omega
            have hle := u_le_openKnot_of_le D hm j (q := ⟨(i : Nat), hlt⟩) hi
            simpa [knotAt, hlt, hle]
          exact not_lt_of_ge (le_trans hTi hs.1) hy_lt
        · have hy_eq : y = D.u j := by
            have hle : y ≤ D.u j := le_of_not_gt hu_y
            exact le_antisymm hle (le_of_not_gt hy_lt)
          have hN' : splineOn D.openKnot (i : Nat) (m - 2) (D.u j) = 0 := by
            by_cases hi_eq : (i : Nat) = m - 1 + (D.beta j : Nat)
            · have hi' : i = ⟨m - 1 + (D.beta j : Nat), by
                have hi'' := i.isLt
                have hb := (D.beta j).isLt
                have hm' := D.hm
                omega⟩ := by
                apply Fin.ext
                exact hi_eq
              rw [hi']
              have hconv : D.u j = knotAt D.openKnot (m - 1 + (D.beta j : Nat)) := by
                have hlt1 : m - 1 + (D.beta j : Nat) < 4 * m - 2 := by
                  have hb := (D.beta j).isLt
                  have hm' := D.hm
                  omega
                have hA : ¬(m - 1 + (D.beta j : Nat) < m - 1) := by
                  have hb := (D.beta j).isLt
                  omega
                have hz : m - 1 + (D.beta j : Nat) < 3 * m - 1 := by
                  have hb := (D.beta j).isLt
                  have hm' := D.hm
                  omega
                have hsub : m - 1 + (D.beta j : Nat) - (m - 1) = (D.beta j : Nat) := by omega
                symm
                rw [knotAt_lt D.openKnot _ hlt1]
                simp [TwoFanData.openKnot, hA, hz, hsub]
                rfl
              rw [hconv]
              apply splineOn_leftEndpoint_zero D.openKnot_mono
              · omega
              · have hlt1 : m - 1 + (D.beta j : Nat) < 4 * m - 2 := by
                  have hb := (D.beta j).isLt
                  have hm' := D.hm
                  omega
                have hlt2 : m - 1 + (D.beta j : Nat) + 1 < 4 * m - 2 := by
                  have hb := (D.beta j).isLt
                  have hm' := D.hm
                  omega
                rw [knotAt_lt D.openKnot _ hlt1, knotAt_lt D.openKnot _ hlt2]
                simpa [TwoFanData.mergeOpenIndex] using (D.openKnot_u_neighbor hm j)
            · by_contra hne'
              have hsupport := splineOn_support D.openKnot_mono (i : Nat) (m - 2) (D.u j) hne'
              have hTi : D.u j < knotAt D.openKnot (i : Nat) := by
                have hlt : (i : Nat) < 4 * m - 2 := by
                  have hi' := i.isLt
                  have hm' := D.hm
                  omega
                have hltm : m - 1 + (D.beta j : Nat) + 1 < 4 * m - 2 := by
                  have hb := (D.beta j).isLt
                  have hm' := D.hm
                  omega
                have hmono : knotAt D.openKnot (m - 1 + (D.beta j : Nat) + 1) ≤
                    knotAt D.openKnot (i : Nat) := by
                  rw [knotAt_lt D.openKnot _ hltm, knotAt_lt D.openKnot _ hlt]
                  exact D.openKnot_mono (Fin.le_iff_val_le_val.mpr
                    (by omega : m - 1 + (D.beta j : Nat) + 1 ≤ (i : Nat)))
                have hTu : D.u j < knotAt D.openKnot (m - 1 + (D.beta j : Nat) + 1) := by
                  rw [knotAt_lt D.openKnot _ hltm]
                  simpa [D.openKnot_beta] using (D.openKnot_u_neighbor hm j)
                exact lt_of_lt_of_le hTu hmono
              exact not_lt_of_ge hsupport.1 hTi
          exact hne (by rw [hy_eq]; exact hN')
      simp [hi, hN]
    · simp [hi]
end ColomboGeneralK2.Odd

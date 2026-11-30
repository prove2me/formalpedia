-- Prove2me | solution 1 for ColomboGeneralK2.Odd.paper_marsden_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:04.945155+00:00
-- url     : https://prove2.me/submissions/1b3da031-588e-4d87-91e4-5c36ee97c151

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
import Theorems.hex_b4.hex_73.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mono
import Theorems.hex_18.hex_e9.Thm_ColomboGeneralK2_Odd_openKnot_le_s_of_le
import Theorems.hex_7c.hex_81.Thm_ColomboGeneralK2_Odd_s_le_openKnot_of_le
import Theorems.hex_52.hex_29.Thm_ColomboGeneralK2_Odd_paper_leftFactor_eq_zero
import Theorems.hex_d1.hex_24.Thm_ColomboGeneralK2_Odd_paper_marsden_identity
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
    truncPow (m - 2) (D.s j - y) =
      ∑ i : Fin (3 * m - 1),
        (if (i : Nat) ≤ (D.alpha j : Nat) then
          ∏ h : Fin (m - 2), (D.s j - D.openKnot (D.slideIndex i h))
        else 0) * paperBSpline D i y := by
  letI : NeZero (4 * m - 2) := ⟨by have hm' := D.hm; omega⟩
  have hfull := paper_marsden_identity D hm (D.s j) y hy
  by_cases hy_s : y < D.s j
  · have htrunc : truncPow (m - 2) (D.s j - y) = (D.s j - y) ^ (m - 2) := by
      rw [truncPow_of_pos]
      exact sub_pos.mpr hy_s
    rw [htrunc, hfull]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (i : Nat) ≤ (D.alpha j : Nat)
    · simp [hi]
    · have hi' : (D.alpha j : Nat) < (i : Nat) := Nat.lt_of_not_ge hi
      by_cases hi2 : (i : Nat) ≤ (D.alpha j : Nat) + (m - 2)
      · have hzero := paper_leftFactor_eq_zero D hm j hi' hi2
        simp [hi, hzero]
      · have hN : paperBSpline D i y = 0 := by
          unfold paperBSpline
          by_contra hne
          have hs := splineOn_support D.openKnot_mono (i : Nat) (m - 2) y hne
          have hTi : D.s j ≤ knotAt D.openKnot (i : Nat) := by
            have hlt : (i : Nat) < 4 * m - 2 := by
              have hi'' := i.isLt
              have hm' := D.hm
              omega
            have hsle := s_le_openKnot_of_le D hm j (q := ⟨(i : Nat), hlt⟩)
              (by omega : m - 1 + (D.alpha j : Nat) ≤ (i : Nat))
            simpa [knotAt, hlt, hsle]
          exact not_lt_of_ge (le_trans hTi hs.1) hy_s
        simp [hi, hN]
  · have htrunc : truncPow (m - 2) (D.s j - y) = 0 := by
      rw [truncPow_of_nonpos]
      exact sub_nonpos.mpr (le_of_not_gt hy_s)
    rw [htrunc]
    symm
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : (i : Nat) ≤ (D.alpha j : Nat)
    · have hN : paperBSpline D i y = 0 := by
        unfold paperBSpline
        by_contra hne
        have hs := splineOn_support D.openKnot_mono (i : Nat) (m - 2) y hne
        have hT : knotAt D.openKnot ((i : Nat) + (m - 2) + 1) ≤ D.s j := by
          have hlt : (i : Nat) + (m - 2) + 1 < 4 * m - 2 := by
            have hi' := i.isLt
            have hm' := D.hm
            omega
          have hle := openKnot_le_s_of_le D hm j (q := ⟨(i : Nat) + (m - 2) + 1, hlt⟩)
            (by omega : (i : Nat) + (m - 2) + 1 ≤ m - 1 + (D.alpha j : Nat))
          simpa [knotAt, hlt, hle]
        exact (not_lt_of_ge (le_of_not_gt hy_s)) (lt_of_lt_of_le hs.2 hT)
      simp [hi, hN]
    · simp [hi]
end ColomboGeneralK2.Odd

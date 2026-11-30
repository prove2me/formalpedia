-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.openKnot_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:46:03.684184+00:00
-- url     : https://prove2.me/submissions/e0a33c7b-619d-4e7c-960f-b90e3362a4a5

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
open ColomboGeneralK2.Odd.TwoFanData
namespace ColomboGeneralK2.Odd.TwoFanData
theorem _root_.solution {m : Nat} (D : TwoFanData m) : Monotone D.openKnot := by
  intro a b hab
  have hab' : (a : Nat) ≤ (b : Nat) := Fin.le_iff_val_le_val.mp hab
  unfold openKnot
  by_cases ha : (a : Nat) < m - 1
  · simp only [dif_pos ha]
    by_cases hb : (b : Nat) < m - 1
    · simp [hb]
    · simp only [dif_neg hb]
      by_cases hz : (b : Nat) < 3 * m - 1
      · simp [hz]
        exact (D.leftAnchor_lt ⟨(b : Nat) - (m - 1), by
          have hm := D.hm
          have hb' := b.isLt
          omega⟩).le
      · simp [hz]
        exact le_trans
          (D.leftAnchor_lt ⟨0, by have hm := D.hm; omega⟩).le
          (D.lt_rightAnchor ⟨0, by have hm := D.hm; omega⟩).le
  · by_cases haz : (a : Nat) < 3 * m - 1
    · simp only [dif_neg ha, dif_pos haz]
      by_cases hb : (b : Nat) < 3 * m - 1
      · have hbA : ¬(b : Nat) < m - 1 := by omega
        simp only [dif_pos hb, hbA, dif_neg, not_false_eq_true]
        exact D.z_strict.monotone (show (⟨(a : Nat) - (m - 1), by
            have ha' := a.isLt
            have hm := D.hm
            omega⟩ : Fin (2 * m)) ≤ ⟨(b : Nat) - (m - 1), by
            have hb' := b.isLt
            have hm := D.hm
            omega⟩ from Fin.le_iff_val_le_val.mpr (Nat.sub_le_sub_right hab' (m - 1)))
      · have hbA : ¬(b : Nat) < m - 1 := by omega
        simp only [dif_neg hb, hbA, dif_neg, not_false_eq_true]
        exact (D.lt_rightAnchor ⟨(a : Nat) - (m - 1), by
          have ha' := a.isLt
          have hm := D.hm
          omega⟩).le
    · simp only [dif_neg ha, dif_neg haz]
      by_cases hb : (b : Nat) < 3 * m - 1
      · exfalso
        have hba : b < a := by
          have ha3 : 3 * m - 1 ≤ (a : Nat) := le_of_not_gt haz
          omega
        exact (not_le_of_gt hba) hab'
      · have hbA : ¬(b : Nat) < m - 1 := by omega
        simp [hb, hbA]
end ColomboGeneralK2.Odd.TwoFanData

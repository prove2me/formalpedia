-- Prove2me | solution 1 for ColomboGeneralK2.Odd.splineOn_flat_selector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:01.940987+00:00
-- url     : https://prove2.me/submissions/126032a6-563f-4b69-abd4-fc447a9ffa38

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
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) (k : Nat) {a b : Nat} (hab : a ≤ b) (hbn : b + 1 < n) (hbk : k ≤ b - a)
    (hflat : ∀ j, a ≤ j → j ≤ b → knotAt K j = τ)
    (hleft : knotAt K (a - 1) < τ) (hright : τ < knotAt K (b + 1)) :
    ∀ i : Nat, i + k + 1 ≤ n → splineOn K i k τ = if i = b - k then 1 else 0 := by
  revert hbk
  induction k with
  | zero =>
      intro hbk i hi
      rw [splineOn_zero]
      by_cases hib : i = b
      · rw [hib]
        have hKi : knotAt K b = τ := hflat b hab (by omega)
        have hcond : knotAt K b ≤ τ ∧ τ < knotAt K (b + 1) := ⟨hKi.le, hright⟩
        simp [hcond]
      · have hnot : ¬ (knotAt K i ≤ τ ∧ τ < knotAt K (i + 1)) := by
          rintro ⟨hle, hlt⟩
          have hne : i ≠ b := by intro h; exact hib h
          by_cases hil : i < b
          · have hmono : knotAt K (i + 1) ≤ knotAt K b := knotAt_mono hK (by omega)
            have hKb : knotAt K b = τ := hflat b hab (by omega)
            exact not_lt_of_ge (le_trans hmono (le_of_eq hKb)) hlt
          · have hgt : b < i := lt_of_le_of_ne (le_of_not_gt hil) (Ne.symm hne)
            have hmono : knotAt K (b + 1) ≤ knotAt K i := knotAt_mono hK (by omega)
            exact not_le_of_gt hright (le_trans hmono hle)
        simp [hnot, hib]
  | succ k ih =>
      intro hbk i hi
      rw [splineOn_succ]
      have hbk' : k ≤ b - a := by omega
      have hih_i : splineOn K i k τ = if i = b - k then 1 else 0 :=
        ih hbk' i (by omega)
      have hih_i1 : splineOn K (i + 1) k τ = if i + 1 = b - k then 1 else 0 :=
        ih hbk' (i + 1) (by omega)
      rw [hih_i, hih_i1]
      by_cases h1 : i = b - (k + 1)
      · subst h1
        have hnot_i : ¬ (b - (k + 1) = b - k) := by omega
        have hpos_i1 : b - (k + 1) + 1 = b - k := by omega
        simp [hnot_i, hpos_i1]
        unfold wRK
        rw [show b - (k + 1) + k + 2 = b + 1 by omega, show b - (k + 1) + 1 = b - k by omega]
        have hKbk : knotAt K (b - k) = τ := hflat (b - k) (by omega) (by omega)
        rw [hKbk]
        have hnum : knotAt K (b + 1) - τ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hright)
        simp [hnum]
      · by_cases h2 : i = b - k
        · subst h2
          have hi1_not : ¬ (b - k + 1 = b - k) := by omega
          simp [hi1_not, h1]
          unfold wLK
          rw [show b - k + k + 1 = b + 1 by omega]
          have hKbk : knotAt K (b - k) = τ := hflat (b - k) (by omega) (by omega)
          rw [hKbk]
          simp
        · have hi_not : ¬ (i = b - k) := h2
          have hi1_not : ¬ (i + 1 = b - k) := by omega
          simp [hi_not, hi1_not, h1]
end ColomboGeneralK2.Odd

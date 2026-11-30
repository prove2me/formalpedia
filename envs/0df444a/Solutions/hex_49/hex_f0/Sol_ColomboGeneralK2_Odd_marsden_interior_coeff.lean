-- Prove2me | solution 1 for ColomboGeneralK2.Odd.marsden_interior_coeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:58.269772+00:00
-- url     : https://prove2.me/submissions/9aec13ce-c812-4e37-9af0-dbd89d6fe98c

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
import Theorems.hex_72.hex_be.Thm_ColomboGeneralK2_Odd_marsdenPsi_succ
import Theorems.hex_74.hex_6c.Thm_ColomboGeneralK2_Odd_marsdenPsi_succ_pred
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
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (d j : Nat) (t y : ℝ) (hj0 : 0 < j) (hne : knotAt K (j + d + 1) ≠ knotAt K j) :
    ((t - knotAt K (j + d + 1)) * marsdenPsi K d j t * wLK K j d y +
        (t - knotAt K (j + d)) * marsdenPsi K d (j - 1) t * wRK K (j - 1) d y) *
          splineOn K j d y =
      (t - y) * marsdenPsi K d j t * splineOn K j d y := by
  have hwL : wLK K j d y = (y - knotAt K j) / (knotAt K (j + d + 1) - knotAt K j) := by
    unfold wLK
    by_cases hz : knotAt K (j + d + 1) - knotAt K j = 0
    · exfalso
      exact hne (sub_eq_zero.mp hz)
    · simp [hz]
  have hwR : wRK K (j - 1) d y =
      (knotAt K (j + d + 1) - y) / (knotAt K (j + d + 1) - knotAt K j) := by
    unfold wRK
    have hshift : j - 1 + d + 2 = j + d + 1 := by omega
    have hshift' : j - 1 + 1 = j := Nat.sub_add_cancel hj0
    rw [hshift, hshift']
    by_cases hz : knotAt K (j + d + 1) - knotAt K j = 0
    · exfalso
      exact hne (sub_eq_zero.mp hz)
    · simp [hz]
  have hcoeff : (t - knotAt K (j + d + 1)) * marsdenPsi K d j t * wLK K j d y +
        (t - knotAt K (j + d)) * marsdenPsi K d (j - 1) t * wRK K (j - 1) d y =
      (t - y) * marsdenPsi K d j t := by
    rw [hwL, hwR]
    rcases d with _ | d'
    · simp [marsdenPsi]
      field_simp [sub_ne_zero.mpr hne]
      ring
    · have hpsi1 : marsdenPsi K (d' + 1) j t =
          marsdenPsi K d' j t * (t - knotAt K (j + d' + 1)) := marsdenPsi_succ K d' j t
      have hpsi0 : marsdenPsi K (d' + 1) (j - 1) t =
          (t - knotAt K j) * marsdenPsi K d' j t := marsdenPsi_succ_pred K hj0 t
      rw [hpsi1, hpsi0]
      field_simp [sub_ne_zero.mpr hne]
      ring_nf
  rw [hcoeff]
end ColomboGeneralK2.Odd

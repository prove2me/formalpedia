-- Prove2me | solution 1 for ColomboGeneralK2.det_pivotBlock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:24:04.805927+00:00
-- url     : https://prove2.me/submissions/d3646bb7-d8e7-4e73-a6b8-6264f612c60a

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
import Theorems.hex_56.hex_06.Thm_ColomboGeneralK2_pfRowTransform_coordinatePair_apply
import Theorems.hex_5c.hex_4c.Thm_ColomboGeneralK2_skew_congruence
import Theorems.hex_b4.hex_6b.Thm_ColomboGeneralK2_pfPivotShear_zero
import Theorems.hex_ac.hex_e7.Thm_ColomboGeneralK2_pfPivotShear_one
import Theorems.hex_e4.hex_70.Thm_ColomboGeneralK2_pfTailIndex_ne_zero
import Theorems.hex_bb.hex_ff.Thm_ColomboGeneralK2_pfTailIndex_ne_one
import Theorems.hex_40.hex_07.Thm_ColomboGeneralK2_pfPivotShear_tail
import Theorems.hex_84.hex_d9.Thm_ColomboGeneralK2_pfPivotBlock_zero_tail
import Theorems.hex_3c.hex_0c.Thm_ColomboGeneralK2_pfPivotBlock_one_tail
import Theorems.hex_6c.hex_f0.Thm_ColomboGeneralK2_pfPivotBlock_zero_one
import Theorems.hex_c9.hex_b1.Thm_ColomboGeneralK2_pfTailIndex_eq_succ_succ
import Theorems.hex_3d.hex_c5.Thm_ColomboGeneralK2_skew_diagonal_zero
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
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_62.hex_8c.Thm_ColomboGeneralK2_Odd_splitDet_self
import Theorems.hex_2f.hex_47.Thm_ColomboGeneralK2_Odd_splitMatrix_self
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_7b.hex_5a.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_one
import Theorems.hex_1d.hex_00.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_three
import Theorems.hex_c9.hex_51.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_two
import Theorems.hex_ce.hex_a2.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_left
import Theorems.hex_bf.hex_bd.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_right
import Theorems.hex_a5.hex_86.Thm_ColomboGeneralK2_pairColumnEquiv_left_val
import Theorems.hex_9c.hex_81.Thm_ColomboGeneralK2_pairColumnEquiv_right_val
import Theorems.hex_76.hex_79.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_left
import Theorems.hex_72.hex_10.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_right
import Theorems.hex_77.hex_5e.Thm_ColomboGeneralK2_perfectShufflePerm_sign_one
import Theorems.hex_87.hex_43.Thm_ColomboGeneralK2_perfectShufflePerm_sign_three
import Theorems.hex_c9.hex_67.Thm_ColomboGeneralK2_perfectShufflePerm_sign_two
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_ec.hex_eb.Thm_ColomboGeneralK2_sumSideEquiv_inl
import Theorems.hex_9b.hex_41.Thm_ColomboGeneralK2_sumSideEquiv_inr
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
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splitDet_self
attribute [local simp] ColomboGeneralK2.Odd.splitMatrix_self
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_one
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_three
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_two
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_left
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_right
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_left_val
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_right_val
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_left
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_right
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_one
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_three
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_two
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inl
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inr


attribute [local simp] ColomboGeneralK2.pfRowTransform_coordinatePair_apply
attribute [local simp] ColomboGeneralK2.pfPivotShear_zero
attribute [local simp] ColomboGeneralK2.pfPivotShear_one
attribute [local simp] ColomboGeneralK2.pfTailIndex_ne_zero
attribute [local simp] ColomboGeneralK2.pfTailIndex_ne_one
attribute [local simp] ColomboGeneralK2.pfPivotShear_tail
attribute [local simp] ColomboGeneralK2.pfTailIndex_eq_succ_succ

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) Real)
    (hA : ∀ i j, A j i = -A i j) (hp : A 0 1 ≠ 0) :
    let B := pfPivotShear A * A * (pfPivotShear A).transpose
    B.det = (A 0 1) ^ 2 *
      (B.submatrix (pfTailIndex n) (pfTailIndex n)).det := by
  dsimp only
  let B := pfPivotShear A * A * (pfPivotShear A).transpose
  have hBskew : ∀ i j, B j i = -B i j :=
    skew_congruence A (pfPivotShear A) hA
  change B.det = (A 0 1) ^ 2 *
    (B.submatrix (pfTailIndex n) (pfTailIndex n)).det
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_succ]
  have h00 : B 0 0 = 0 := skew_diagonal_zero B hBskew 0
  rw [h00]
  simp only [mul_zero, zero_mul, zero_add]
  rw [Fin.sum_univ_succ]
  have htail : ∀ k : Fin (2 * n), B 0 (Fin.succ (Fin.succ k)) = 0 := by
    intro k
    rw [← pfTailIndex_eq_succ_succ k]
    exact pfPivotBlock_zero_tail A hA hp k
  simp_rw [htail]
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hone : Fin.succ (0 : Fin (2 * n + 1)) = (1 : Fin (2 * (n + 1))) := rfl
  rw [hone, show B 0 1 = A 0 1 by exact pfPivotBlock_zero_one A]
  let C := B.submatrix Fin.succ (Fin.succ (0 : Fin (2 * n + 1))).succAbove
  change (-1 : Real) ^ (1 : Nat) * A 0 1 * C.det = _
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_succ]
  have hC00 : C 0 0 = -A 0 1 := by
    change B 1 0 = -A 0 1
    rw [hBskew 0 1]
    have hB01 : B 0 1 = A 0 1 := by
      dsimp only [B]
      exact pfPivotBlock_zero_one A
    rw [hB01]
  rw [hC00]
  have hminor : C.submatrix Fin.succ (0 : Fin (2 * n + 1)).succAbove =
      B.submatrix (pfTailIndex n) (pfTailIndex n) := by
    dsimp only [C]
    ext i j
    rfl
  rw [hminor]
  have hCtail : ∀ k : Fin (2 * n), C 0 (Fin.succ k) = 0 := by
    intro k
    change B 1 (pfTailIndex n k) = 0
    exact pfPivotBlock_one_tail A hA hp k
  simp_rw [hCtail]
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  norm_num
  ring
end ColomboGeneralK2

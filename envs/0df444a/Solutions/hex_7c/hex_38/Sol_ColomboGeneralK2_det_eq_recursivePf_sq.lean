-- Prove2me | solution 1 for ColomboGeneralK2.det_eq_recursivePf_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:23.631209+00:00
-- url     : https://prove2.me/submissions/8f704f69-57c4-4af2-89f6-69a04b4c9bbd

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
import Theorems.hex_56.hex_06.Thm_ColomboGeneralK2_pfRowTransform_coordinatePair_apply
import Theorems.hex_b4.hex_6b.Thm_ColomboGeneralK2_pfPivotShear_zero
import Theorems.hex_ac.hex_e7.Thm_ColomboGeneralK2_pfPivotShear_one
import Theorems.hex_e4.hex_70.Thm_ColomboGeneralK2_pfTailIndex_ne_zero
import Theorems.hex_bb.hex_ff.Thm_ColomboGeneralK2_pfTailIndex_ne_one
import Theorems.hex_40.hex_07.Thm_ColomboGeneralK2_pfPivotShear_tail
import Theorems.hex_c9.hex_b1.Thm_ColomboGeneralK2_pfTailIndex_eq_succ_succ
import Theorems.hex_67.hex_ae.Thm_ColomboGeneralK2_recursivePf_sq_eq_det_of_pivot
import Theorems.hex_3c.hex_ff.Thm_ColomboGeneralK2_pfPivotPerturb_skew
import Theorems.hex_c0.hex_c0.Thm_ColomboGeneralK2_pfPivotPerturb_zero_one
import Theorems.hex_f5.hex_5c.Thm_ColomboGeneralK2_tendsto_pfPivotPerturb
import Theorems.hex_d0.hex_04.Thm_ColomboGeneralK2_continuous_recursivePf
import Theorems.hex_05.hex_aa.Thm_ColomboGeneralK2_continuous_matrix_det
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
attribute [local simp] ColomboGeneralK2.pfPivotPerturb_zero_one

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000
namespace ColomboGeneralK2
theorem _root_.solution : ∀ (m : Nat)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) Real),
    (∀ i j, A j i = -A i j) → A.det = (recursivePf m A) ^ 2 := by
  intro m
  induction m with
  | zero =>
      intro A hA
      simp [recursivePf]
  | succ n ih =>
      intro A hA
      by_cases hp : A 0 1 ≠ 0
      · exact recursivePf_sq_eq_det_of_pivot A hA hp ih
      · let ε : ℕ → Real := fun k ↦ 1 / ((k : Real) + 1)
        let Aε : ℕ → Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) Real :=
          fun k ↦ pfPivotPerturb A (ε k)
        have hε : Filter.Tendsto ε Filter.atTop (nhds 0) := by
          simpa only [ε] using
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : Real) + 1))
                Filter.atTop (nhds 0))
        have hAε : Filter.Tendsto Aε Filter.atTop (nhds A) := by
          exact tendsto_pfPivotPerturb A hε
        have hskew (k : ℕ) : ∀ i j, Aε k j i = -Aε k i j :=
          pfPivotPerturb_skew A hA (ε k)
        have hpivot (k : ℕ) : Aε k 0 1 ≠ 0 := by
          rw [show Aε k 0 1 = A 0 1 + ε k by
            exact pfPivotPerturb_zero_one A (ε k)]
          rw [not_ne_iff.mp hp, zero_add]
          dsimp only [ε]
          positivity
        have heq (k : ℕ) : (Aε k).det = (recursivePf (n + 1) (Aε k)) ^ 2 :=
          recursivePf_sq_eq_det_of_pivot (Aε k) (hskew k) (hpivot k) ih
        have hdet : Filter.Tendsto (fun k ↦ (Aε k).det) Filter.atTop (nhds A.det) :=
          (continuous_matrix_det (2 * (n + 1))).continuousAt.tendsto.comp hAε
        have hpf : Filter.Tendsto
            (fun k ↦ recursivePf (n + 1) (Aε k))
            Filter.atTop (nhds (recursivePf (n + 1) A)) :=
          (continuous_recursivePf (n + 1)).continuousAt.tendsto.comp hAε
        have hsq : Filter.Tendsto
            (fun k ↦ (recursivePf (n + 1) (Aε k)) ^ 2)
            Filter.atTop (nhds ((recursivePf (n + 1) A) ^ 2)) := hpf.pow 2
        have hdet' : Filter.Tendsto
            (fun k ↦ (recursivePf (n + 1) (Aε k)) ^ 2)
            Filter.atTop (nhds A.det) :=
          hdet.congr' (Filter.Eventually.of_forall heq)
        exact tendsto_nhds_unique hdet' hsq
end ColomboGeneralK2

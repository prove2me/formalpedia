-- Prove2me | solution 1 for ColomboGeneralK2.Odd.central_split_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:37.664155+00:00
-- url     : https://prove2.me/submissions/b436077b-cddd-4ec9-b105-c69dc287f6ea

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_0c.hex_78.Def_ColomboGeneralK2_OddCentralStrictness
import Theorems.hex_81.hex_67.Thm_ColomboGeneralK2_OddSeparatedPowers_rightSeparatedPowers_det_pos
import Theorems.hex_20.hex_41.Thm_ColomboGeneralK2_OddSeparatedPowers_separatedPowers_det_pos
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


section
namespace ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
private theorem groupedSplitMatrix_grouped_blocks
    {m r : Nat} {x : Fin (2 * m) → Real} {t : Fin m → Real}
    (ht : t ∈ centralSimplex x) :
    (groupedSplitMatrix r x t).submatrix (groupedColumnEquiv m)
        (groupedColumnEquiv m) =
      Matrix.fromBlocks
        (Matrix.of fun i j ↦
          (t j - x (groupedColumnEquiv m (Sum.inl i))) ^ r)
        0 0
        (Matrix.of fun i j ↦
          (x (groupedColumnEquiv m (Sum.inr i)) - t j) ^ r) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.submatrix_apply, groupedSplitMatrix, groupedPairMatrix,
      Equiv.symm_apply_apply, betaColumns_zero, Matrix.fromBlocks_apply₁₁,
      Matrix.of_apply]
    rw [leftKernel, truncPow_of_pos (by linarith [(ht.2 i j).1])]
  · simp only [Matrix.submatrix_apply, groupedSplitMatrix, groupedPairMatrix,
      Equiv.symm_apply_apply, betaColumns_one, Matrix.fromBlocks_apply₁₂]
    change rightKernel r x (t _) (groupedColumnEquiv m (Sum.inl _)) = 0
    rw [rightKernel, truncPow_of_nonpos]
    linarith [(ht.2 i j).1]
  · simp only [Matrix.submatrix_apply, groupedSplitMatrix, groupedPairMatrix,
      Equiv.symm_apply_apply, betaColumns_zero, Matrix.fromBlocks_apply₂₁]
    change leftKernel r x (t _) (groupedColumnEquiv m (Sum.inr _)) = 0
    rw [leftKernel, truncPow_of_nonpos]
    linarith [(ht.2 i j).2]
  · simp only [Matrix.submatrix_apply, groupedSplitMatrix, groupedPairMatrix,
      Equiv.symm_apply_apply, betaColumns_one, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply]
    rw [rightKernel, truncPow_of_pos (by linarith [(ht.2 i j).2])]
end
end ColomboGeneralK2.Odd
end

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m r : Nat} {x : Fin (2 * m) → Real}
    {t : Fin m → Real} (_hm : 0 < m) (hmr : m - 1 ≤ r)
    (hx : StrictMono x) (ht : t ∈ centralSimplex x) :
    0 < (groupedSplitMatrix r x t).det := by
  let y : Fin m → Real := fun i ↦ x (groupedColumnEquiv m (Sum.inl i))
  let w : Fin m → Real := fun i ↦ x (groupedColumnEquiv m (Sum.inr i))
  have hy : StrictMono y := by
    intro i j hij
    dsimp [y]
    apply hx
    have hlt : Fin.castAdd m i < Fin.castAdd m j := Fin.lt_def.mpr hij
    simpa [groupedColumnEquiv, finSumFinEquiv] using hlt
  have hw : StrictMono w := by
    intro i j hij
    dsimp [w]
    apply hx
    simpa [groupedColumnEquiv, finSumFinEquiv] using hij
  have hleft : 0 <
      (Matrix.of fun i j ↦
        (t j - x (groupedColumnEquiv m (Sum.inl i))) ^ r :
        Matrix (Fin m) (Fin m) Real).det := by
    simpa [y] using
      OddSeparatedPowers.separatedPowers_det_pos hy ht.1
        (fun i j ↦ (ht.2 i j).1) hmr
  have hright : 0 <
      (Matrix.of fun i j ↦
        (x (groupedColumnEquiv m (Sum.inr i)) - t j) ^ r :
        Matrix (Fin m) (Fin m) Real).det := by
    simpa [w] using
      OddSeparatedPowers.rightSeparatedPowers_det_pos ht.1 hw
        (fun i j ↦ (ht.2 j i).2) hmr
  have hdet : (groupedSplitMatrix r x t).det =
      (Matrix.of fun i j ↦
        (t j - x (groupedColumnEquiv m (Sum.inl i))) ^ r :
        Matrix (Fin m) (Fin m) Real).det *
      (Matrix.of fun i j ↦
        (x (groupedColumnEquiv m (Sum.inr i)) - t j) ^ r :
        Matrix (Fin m) (Fin m) Real).det := by
    rw [← Matrix.det_submatrix_equiv_self (groupedColumnEquiv m),
      groupedSplitMatrix_grouped_blocks ht, Matrix.det_fromBlocks_zero₂₁]
  rw [hdet]
  exact mul_pos hleft hright
end ColomboGeneralK2.Odd

-- Prove2me | solution 1 for ColomboGeneralK2.Odd.PairedSplitNonnegative.groupedSplitMatrix_det_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:22:24.806674+00:00
-- url     : https://prove2.me/submissions/d8fadee9-010b-441e-8c84-e94a4addf3f6

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Theorems.hex_06.hex_2d.Thm_ColomboGeneralK2_Odd_splitDet_zero_tendsto_diagonal
import Theorems.hex_62.hex_dc.Thm_ColomboGeneralK2_Odd_splitDet_succ_tendsto_diagonal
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



set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open Filter
open scoped BigOperators Topology
noncomputable section
namespace ColomboGeneralK2.Odd
namespace PairedSplitNonnegative
theorem _root_.solution
    {m : Nat} {r : Nat} {x : Fin (2 * m) → Real} {t : Fin m → Real}
    (hSplit : PairedSplitNonnegative r x) (ht : StrictMono t) :
    0 ≤ (groupedSplitMatrix r x t).det := by
  have hordered_right (ε : Real) : StrictMono (fun q => t q + ε) := by
    intro a b hab
    dsimp
    linarith [ht hab]
  have hpaired (ε : Real) (hε : 0 < ε) :
      Paired t (fun q => t q + ε) := by
    intro q
    dsimp
    linarith
  have hnonneg : ∀ᶠ ε : Real in 𝓝[>] 0,
      0 ≤ splitDet r x t (fun q => t q + ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hSplit _ _ ht (hordered_right ε) (hpaired ε hε)
  have hlim : Tendsto
      (fun ε : Real => splitDet r x t (fun q => t q + ε))
      (𝓝[>] 0) (𝓝 (splitDet r x t t)) := by
    cases r with
    | zero => simpa using splitDet_zero_tendsto_diagonal x t
    | succ r => simpa [Nat.succ_eq_add_one] using splitDet_succ_tendsto_diagonal (r := r) x t
  have hclosed : splitDet r x t t ∈ Set.Ici (0 : Real) :=
    isClosed_Ici.mem_of_tendsto hlim hnonneg
  simpa using hclosed
end PairedSplitNonnegative
end ColomboGeneralK2.Odd

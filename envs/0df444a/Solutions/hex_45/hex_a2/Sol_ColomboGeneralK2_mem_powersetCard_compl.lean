-- Prove2me | solution 1 for ColomboGeneralK2.mem_powersetCard_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:25:52.642023+00:00
-- url     : https://prove2.me/submissions/1a0d844c-51ea-4a60-835e-09f8a0c42e55

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2
variable {K : Type*} [Field K]
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat} (S : Finset (Fin (m + 2))) :
    S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m ↔
      Sᶜ ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard 2 := by
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
  rw [Finset.card_compl]
  simp only [Fintype.card_fin]
  omega
end ColomboGeneralK2

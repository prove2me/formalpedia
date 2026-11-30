-- Prove2me | solution 1 for ColomboGeneralK2.sum_powersetCard_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:05.374783+00:00
-- url     : https://prove2.me/submissions/5069c0f3-b7dc-4d8e-84da-5908de2f463a

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Theorems.hex_45.hex_a2.Thm_ColomboGeneralK2_mem_powersetCard_compl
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
theorem _root_.solution {m : Nat}
    (f g : Finset (Fin (m + 2)) → K)
    (hfg : ∀ S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m,
      f S = g Sᶜ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m, f S) =
      ∑ T ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard 2, g T := by
  apply Finset.sum_nbij' (fun S ↦ Sᶜ) (fun T ↦ Tᶜ)
  · intro S hS
    exact (mem_powersetCard_compl S).mp hS
  · intro T hT
    apply (mem_powersetCard_compl Tᶜ).mpr
    simpa using hT
  · intro S hS
    simp
  · intro T hT
    simp
  · exact hfg
end ColomboGeneralK2

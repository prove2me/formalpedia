-- Prove2me | solution 1 for ColomboGeneralK2.canonicalTail_get
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:23:37.771391+00:00
-- url     : https://prove2.me/submissions/90741f5f-b84a-4f30-8709-e14d337a7a87

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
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
variable {R I J : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution (n : Nat) (k : Fin (2 * n + 1)) :
    (List.ofFn (fun row : Fin (2 * n + 1) ↦
      (Fin.succ row : Fin (2 * (n + 1))))).get
        ⟨k, by simpa only [List.length_ofFn] using k.isLt⟩ = Fin.succ k := by
  rw [List.get_ofFn]
  rfl
end ColomboGeneralK2

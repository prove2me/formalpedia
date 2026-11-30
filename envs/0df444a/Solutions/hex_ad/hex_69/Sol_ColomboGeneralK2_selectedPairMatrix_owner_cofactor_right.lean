-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairMatrix_owner_cofactor_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:20:49.554617+00:00
-- url     : https://prove2.me/submissions/668a2782-5353-4c6c-b31b-1116bf571c6c

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_b3.hex_7d.Thm_ColomboGeneralK2_pairCol_delete_right
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get

set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I (n + 1)) (h : Fin (n + 1)) (k : Fin (2 * n + 1)) :
    ((selectedPairMatrix Z pairs).submatrix Fin.succ
        (pairCol (n + 1) h 1).succAbove).submatrix
          k.succAbove (reducedPairCol h).succAbove =
      selectedPairMatrix (eraseFirstPartnerRows Z k) (erasePairVector pairs h) := by
  ext row col
  let qside := (pairColumnEquiv n).symm col
  have hc : col = pairCol n qside.1 qside.2 := by
    change col = pairColumnEquiv n qside
    exact ((pairColumnEquiv n).apply_symm_apply col).symm
  rw [hc]
  simp only [Matrix.submatrix_apply]
  rw [pairCol_delete_right, selectedPairMatrix_pairCol, selectedPairMatrix_pairCol]
  simp [eraseFirstPartnerRows, erasePairVector]
end ColomboGeneralK2

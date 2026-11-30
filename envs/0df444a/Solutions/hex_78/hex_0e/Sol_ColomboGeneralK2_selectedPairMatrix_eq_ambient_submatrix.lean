-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairMatrix_eq_ambient_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:14.925857+00:00
-- url     : https://prove2.me/submissions/e9dae122-0e54-49d2-85b0-e6849c338e81

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (S : Finset I) (hs : S.card = m) :
    selectedPairMatrix Z (sortedPairVectorOfCard S hs) =
      (ambientPairMatrix Z S).submatrix id (selectedPairColumnEquiv S hs) := by
  ext row col
  simp [selectedPairMatrix, ambientPairMatrix, selectedPairColumnEquiv,
    sortedPairEquiv_apply]
end ColomboGeneralK2

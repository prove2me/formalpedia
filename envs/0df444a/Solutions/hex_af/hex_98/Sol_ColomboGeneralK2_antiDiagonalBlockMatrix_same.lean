-- Prove2me | solution 1 for ColomboGeneralK2.antiDiagonalBlockMatrix_same
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:18:53.384579+00:00
-- url     : https://prove2.me/submissions/08b5818c-73f1-4ad4-bb51-329acbe8bba6

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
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
variable {R I : Type*} [CommRing R] [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution (w : I → R) (U : Finset I)
    (t : {t // t ∈ U}) (a b : Fin 2) :
    antiDiagonalBlockMatrix w U (t, a) (t, b) = skewPairBlock (w t.1) a b := by
  simp [antiDiagonalBlockMatrix]
end ColomboGeneralK2

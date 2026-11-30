-- Prove2me | solution 1 for ColomboGeneralK2.recursivePf_two_eq_pfFour
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:24:51.274634+00:00
-- url     : https://prove2.me/submissions/a330d206-7ac9-47d2-b7e4-baaf124925e1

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
theorem _root_.solution (A : Matrix (Fin 4) (Fin 4) K) :
    recursivePf 2 A = pfFour A := by
  simp [recursivePf, pfFour, Fin.sum_univ_succ]
  ring
end ColomboGeneralK2

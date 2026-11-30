-- Prove2me | solution 1 for ColomboGeneralK2.pairCol_right_mate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:20:23.120033+00:00
-- url     : https://prove2.me/submissions/8f1e46bf-7b9d-45d9-aba1-06f0e3bb8bbd

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get

set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat} (h : Fin (n + 1)) :
    (pairCol (n + 1) h 1).succAbove (reducedPairCol h) = pairCol (n + 1) h 0 := by
  ext
  simp only [pairCol, pairColumnEquiv, Equiv.trans_apply, finCongr_apply,
    reducedPairCol]
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp_all
end ColomboGeneralK2

-- Prove2me | solution 1 for ColomboGeneralK2.finsetADMSRhs_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:26.14343+00:00
-- url     : https://prove2.me/submissions/c7d1214d-386e-432b-99c6-087ab4794fbf

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol


attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution
    (Z : I → Fin 0 → Fin 2 → R) (w : I → R) (U : Finset I) :
    finsetADMSRhs 0 Z w U = 1 := by
  simp [finsetADMSRhs, selectedPairDetFinset, selectedPairDet,
    sortedPairVectorOfCard]
end ColomboGeneralK2

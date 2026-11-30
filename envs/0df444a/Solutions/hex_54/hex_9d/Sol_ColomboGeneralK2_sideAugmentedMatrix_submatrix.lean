-- Prove2me | solution 1 for ColomboGeneralK2.sideAugmentedMatrix_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:20:53.64219+00:00
-- url     : https://prove2.me/submissions/ee7c8c6f-0345-44b6-99cf-98d5efdde1da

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
omit [CommRing R] [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I n) (t : I) (side : Fin 2) (k : Fin (2 * n + 1)) :
    (sideAugmentedMatrix Z pairs t side).submatrix k.succAbove Fin.succ =
      selectedPairMatrix (eraseFirstPartnerRows Z k) pairs := by
  ext row col
  simp [sideAugmentedMatrix, selectedPairMatrix, eraseFirstPartnerRows]
end ColomboGeneralK2

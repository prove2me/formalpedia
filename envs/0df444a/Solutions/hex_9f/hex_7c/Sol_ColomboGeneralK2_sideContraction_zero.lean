-- Prove2me | solution 1 for ColomboGeneralK2.sideContraction_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:25.681465+00:00
-- url     : https://prove2.me/submissions/ca1e5afa-4674-43a3-9320-c6bd6446a59c

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_54.hex_9d.Thm_ColomboGeneralK2_sideAugmentedMatrix_submatrix
import Theorems.hex_68.hex_76.Thm_ColomboGeneralK2_sideAugmentedMatrix_det_zero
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
omit [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I n) (h : Fin n) (side : Fin 2) :
    (∑ k : Fin (2 * n + 1),
      (-1 : R) ^ (k : Nat) * Z (pairs.get h) (Fin.succ k) side *
        selectedPairDet (eraseFirstPartnerRows Z k) pairs) = 0 := by
  have hz := sideAugmentedMatrix_det_zero Z pairs h side
  rw [Matrix.det_succ_column_zero] at hz
  simpa only [sideAugmentedMatrix, Fin.cases_zero, selectedPairDet,
    sideAugmentedMatrix_submatrix] using hz
end ColomboGeneralK2

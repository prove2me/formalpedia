-- Prove2me | solution 1 for ColomboGeneralK2.sideAugmentedMatrix_det_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:00.83041+00:00
-- url     : https://prove2.me/submissions/01b046c3-ea83-4536-a02d-545ad056ab02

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
omit [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I n) (h : Fin n) (side : Fin 2) :
    (sideAugmentedMatrix Z pairs (pairs.get h) side).det = 0 := by
  apply Matrix.det_zero_of_column_eq (i := 0) (j := Fin.succ (pairCol n h side))
  · exact ne_of_lt (Fin.succ_pos _)
  intro row
  simp [sideAugmentedMatrix, pairCol]
end ColomboGeneralK2

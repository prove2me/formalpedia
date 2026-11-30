-- Prove2me | solution 1 for ColomboGeneralK2.ambient_mul_antiDiagonal_mul_transpose_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:25:47.956131+00:00
-- url     : https://prove2.me/submissions/a98575fb-8ef1-4189-b0d9-74f5454a3669

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_35.hex_09.Thm_ColomboGeneralK2_ambient_mul_antiDiagonal_apply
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
variable {R I : Type*} [CommRing R] [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (w : I → R) (U : Finset I)
    (i j : Fin (2 * m)) :
    ((ambientPairMatrix Z U * antiDiagonalBlockMatrix w U) *
        (ambientPairMatrix Z U).transpose) i j =
      pullbackFinset Z w U i j := by
  rw [Matrix.mul_apply]
  rw [pullbackFinset]
  rw [← Finset.sum_attach U]
  rw [Finset.attach_eq_univ]
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two, ambient_mul_antiDiagonal_apply]
  simp only [Matrix.transpose_apply, ambientPairMatrix, skewPairBlock, pairWedge]
  apply Finset.sum_congr rfl
  intro t ht
  simp [Fin.sum_univ_two]
  ring
end ColomboGeneralK2

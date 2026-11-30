-- Prove2me | solution 1 for ColomboGeneralK2.det_submatrix_rowEquiv_pairBlockPerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:15.601349+00:00
-- url     : https://prove2.me/submissions/2a8fbce8-ed32-4ae1-8289-777291942c7d

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Theorems.hex_2a.hex_b0.Thm_ColomboGeneralK2_det_submatrix_pairBlockPerm
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Nat}
    (row : (Fin n × Fin 2) ≃ ι) (σ : Equiv.Perm (Fin n))
    (M : Matrix ι (Fin n × Fin 2) R) :
    (M.submatrix row (pairBlockPerm σ)).det =
      (M.submatrix row id).det := by
  simpa [Matrix.submatrix_submatrix, Function.comp_def] using
    det_submatrix_pairBlockPerm σ (M.submatrix row id)
end ColomboGeneralK2

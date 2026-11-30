-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.rawHighBlock_not_always_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:30.586333+00:00
-- url     : https://prove2.me/submissions/c2e3397b-e2bf-47c4-b5ae-792f09cae499

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Theorems.hex_59.hex_a0.Thm_ColomboGeneralK2_VandermondeKernel_pairWedge_Xpair
import Theorems.hex_e5.hex_74.Thm_ColomboGeneralK2_VandermondeKernel_naturalColumnEquiv_inl
import Theorems.hex_26.hex_42.Thm_ColomboGeneralK2_VandermondeKernel_naturalColumnEquiv_inr
import Theorems.hex_87.hex_63.Thm_ColomboGeneralK2_VandermondeKernel_horizontalBlocks_inl
import Theorems.hex_4b.hex_37.Thm_ColomboGeneralK2_VandermondeKernel_horizontalBlocks_inr
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_71.hex_1b.Thm_ColomboGeneralK2_naturalFinsetShuffle_sign
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.finsetPairedShuffle_sign
attribute [local simp] ColomboGeneralK2.naturalFinsetShuffle_sign
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_right
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.VandermondeKernel.pairWedge_Xpair
attribute [local simp] ColomboGeneralK2.VandermondeKernel.naturalColumnEquiv_inl
attribute [local simp] ColomboGeneralK2.VandermondeKernel.naturalColumnEquiv_inr
attribute [local simp] ColomboGeneralK2.VandermondeKernel.horizontalBlocks_inl
attribute [local simp] ColomboGeneralK2.VandermondeKernel.horizontalBlocks_inr

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution :
    rawHighBlock (K := ℚ) 1 (fun i : Fin 2 ↦ if i = 0 then 0 else 1) 1 0 = -1 := by
  simp [rawHighBlock, rawKernelMatrix, shiftedRootPolynomial, rootPolynomial,
    highColumn, Fin.prod_univ_succ]
end ColomboGeneralK2.VandermondeKernel

-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.stepAuxiliaryPolynomial_roots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T18:57:47.375538+00:00
-- url     : https://prove2.me/submissions/9a5d5494-c147-4d65-8f22-6eee950508f8

import Definitions.hex_36.hex_f8.Def_QEC_Coding_AlgebraicGeometry_Towers_AuxiliaryMinpoly
import Definitions.hex_6a.hex_7a.Def_QEC_Coding_AlgebraicGeometry_Towers_ResidualPolynomial
import Theorems.hex_32.hex_3a.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_algebraMap_reciprocalUniformizer
import Theorems.hex_a5.hex_eb.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_stepIntegralRoot
import Theorems.hex_ec.hex_23.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_stepIntegralUniformizer
import Theorems.hex_4b.hex_56.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_f256ArtinSchreierRoots_card
import Theorems.hex_f1.hex_04.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_mem_f256ArtinSchreierRoots
import Theorems.hex_3d.hex_1e.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_stepAuxiliaryPolynomial_monic
import Theorems.hex_67.hex_fb.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_stepAuxiliaryPolynomial_natDegree
import Theorems.hex_66.hex_43.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_constantsToValuationRing
import Theorems.hex_63.hex_f7.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_apply
import Theorems.hex_a6.hex_dd.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_symm_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.algebraMap_reciprocalUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_stepIntegralRoot
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_stepIntegralUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.stepAuxiliaryPolynomial_natDegree
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.coe_constantsToValuationRing
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_symm_apply



set_option autoImplicit false
open Polynomial
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
theorem _root_.solution (a : F256) :
    (stepAuxiliaryPolynomial a).roots =
      (f256ArtinSchreierRoots a : Finset F256).val := by
  apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
  · intro b hb
    rw [mem_f256ArtinSchreierRoots] at hb
    simp only [stepAuxiliaryPolynomial, eval_add, eval_pow, eval_X, eval_sub,
      eval_C]
    linear_combination hb
  · rw [stepAuxiliaryPolynomial_natDegree, f256ArtinSchreierRoots_card]
  · exact (stepAuxiliaryPolynomial_monic a).ne_zero
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth

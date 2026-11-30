-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalClearedCusp_pullback_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T02:16:14.708008+00:00
-- url     : https://prove2.me/submissions/0c4ebb6a-5657-4613-a5a4-9bee37eda65e

import Definitions.hex_54.hex_57.Def_QEC_Coding_ExpanderCodes_LPSOriginalFullFieldLevelPullback
import Definitions.hex_5a.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalModularEquation
import Definitions.hex_c1.hex_05.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalFunctionField
import Definitions.hex_d5.hex_b8.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeFunctionFieldDegree
import Definitions.hex_00.hex_59.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerModularEquation
import Definitions.hex_b0.hex_74.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalLevelInclusion
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_da.hex_5d.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalClearedMonomial_pullback
import Theorems.hex_74.hex_b5.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalClearingBound_le
import Theorems.hex_9e.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2TwistModularForm_apply
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_even
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_odd
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (M : ℕ) (hM : 0 < M) (B : ℕ)
    (P : Polynomial (Polynomial ℂ))
    (hB : lpsOriginalClearingBound M P ≤ B) (τ : ℍ) :
    lpsOriginalClearedCusp M B P (Function.Periodic.qParam 1 (τ : ℂ)) =
      (Function.Periodic.qParam 1 (τ : ℂ)) ^ B *
        P.eval₂ (Polynomial.evalRingHom (lpsOriginalJInvariant τ))
          (lpsOriginalJDilated M hM τ) := by
  classical
  simp only [lpsOriginalClearedCusp, Finset.sum_apply, Polynomial.eval₂_eq_sum,
    Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum, Polynomial.sum_def,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  rw [lpsOriginalClearedMonomial_pullback M hM B i k
    ((lpsOriginalClearingBound_le M P hk hi).trans hB)]
  ring
end QEC.Coding.TannerLiftedProduct

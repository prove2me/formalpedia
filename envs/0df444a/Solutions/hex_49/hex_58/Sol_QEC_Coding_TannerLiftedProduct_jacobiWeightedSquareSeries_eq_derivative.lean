-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.jacobiWeightedSquareSeries_eq_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T22:09:18.674652+00:00
-- url     : https://prove2.me/submissions/c256ba94-f324-450a-b6c1-5801055e880c

import Definitions.hex_7f.hex_ac.Def_QEC_Coding_ExpanderCodes_JacobiThetaProduct
import Definitions.hex_03.hex_9e.Def_QEC_Coding_ExpanderCodes_JacobiThetaSeries
import Theorems.hex_ba.hex_2a.Thm_QEC_Coding_TannerLiftedProduct_integerTriangularRoots_zero
import Theorems.hex_36.hex_e0.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalBilateralTriangularSeries
import Theorems.hex_b4.hex_67.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalBilateralTriangularSeries
import Theorems.hex_85.hex_98.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalTriangularThetaSeries
import Theorems.hex_41.hex_45.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalTriangularThetaSeries
import Theorems.hex_b1.hex_60.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiWeightedTriangularSeries
import Theorems.hex_d9.hex_d9.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiWeightedSquareSeries
import Theorems.hex_66.hex_93.Thm_QEC_Coding_TannerLiftedProduct_coeff_X_mul_derivative
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_d2.hex_d4.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalIntegerThetaSeries
import Theorems.hex_4f.hex_1b.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiEulerSixProduct
import Theorems.hex_99.hex_b3.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiEulerSquareProduct
import Theorems.hex_6e.hex_62.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiThetaProduct
import Theorems.hex_b2.hex_c0.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiTriangularProduct
import Theorems.hex_55.hex_30.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalIntegerThetaSeries
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSixProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSquareProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiThetaProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiTriangularProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q


attribute [local simp] QEC.Coding.TannerLiftedProduct.integerTriangularRoots_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalBilateralTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalBilateralTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalTriangularThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalTriangularThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedSquareSeries

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Finset PowerSeries
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution :
    jacobiWeightedSquareSeries =
      PowerSeries.C 4 *
        (PowerSeries.X *
          PowerSeries.derivative ℚ rationalIntegerThetaSeries) := by
  ext n
  rw [coeff_jacobiWeightedSquareSeries, PowerSeries.coeff_C_mul,
    coeff_X_mul_derivative, coeff_rationalIntegerThetaSeries]
  calc
    ∑ z ∈ integerSquareRoots n, (2 * (z : ℚ)) ^ 2 =
        ∑ _z ∈ integerSquareRoots n, (4 * n : ℚ) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hz' := (mem_integerSquareRoots_iff n z).mp hz
      have hzq : (z : ℚ) ^ 2 = n := by exact_mod_cast hz'
      nlinarith
    _ = 4 * ((n : ℚ) * (integerSquareRoots n).card) := by
      simp
      ring
end QEC.Coding.TannerLiftedProduct

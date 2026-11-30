-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.jacobiPowerSeriesEvalOne_lhs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T01:42:56.99899+00:00
-- url     : https://prove2.me/submissions/18d3167d-3d12-4d9c-8f92-743429a22edc

import Definitions.hex_ef.hex_1a.Def_QEC_Coding_ExpanderCodes_JacobiCubeReindex
import Definitions.hex_26.hex_84.Def_QEC_Coding_ExpanderCodes_JacobiTripleProductCore
import Definitions.hex_ed.hex_74.Def_QEC_Coding_ExpanderCodes_JacobiTripleProductSpecialization
import Theorems.hex_e1.hex_36.Thm_QEC_Coding_TannerLiftedProduct_jacobiLaurentEvalOne_T
import Theorems.hex_42.hex_38.Thm_QEC_Coding_TannerLiftedProduct_jacobiPowerSeriesEvalOne_X
import Theorems.hex_84.hex_c0.Thm_QEC_Coding_TannerLiftedProduct_jacobiPowerSeriesEvalOne_C_T
import Theorems.hex_c9.hex_30.Thm_QEC_Coding_TannerLiftedProduct_jacobiPowerSeriesEvalOne_qPochhammerInf
import Theorems.hex_a1.hex_5d.Thm_QEC_Coding_TannerLiftedProduct_JacobiTripleProductCore_factors_multipliable
import Theorems.hex_f8.hex_55.Thm_QEC_Coding_TannerLiftedProduct_JacobiTripleProductCore_multipliable_P3_factors
import Theorems.hex_e8.hex_2d.Thm_QEC_Coding_TannerLiftedProduct_JacobiTripleProductCore_multipliable_factors
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_ae.hex_31.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiSignedCubeSeries
import Theorems.hex_cd.hex_25.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiSignedCubeSeriesRaw
import Theorems.hex_d9.hex_d9.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiWeightedSquareSeries
import Theorems.hex_b1.hex_60.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiWeightedTriangularSeries
import Theorems.hex_36.hex_e0.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalBilateralTriangularSeries
import Theorems.hex_d2.hex_d4.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalIntegerThetaSeries
import Theorems.hex_85.hex_98.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalTriangularThetaSeries
import Theorems.hex_4f.hex_1b.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiEulerSixProduct
import Theorems.hex_99.hex_b3.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiEulerSquareProduct
import Theorems.hex_6e.hex_62.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiThetaProduct
import Theorems.hex_b2.hex_c0.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiTriangularProduct
import Theorems.hex_b4.hex_67.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalBilateralTriangularSeries
import Theorems.hex_55.hex_30.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalIntegerThetaSeries
import Theorems.hex_41.hex_45.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalTriangularThetaSeries
import Theorems.hex_ba.hex_2a.Thm_QEC_Coding_TannerLiftedProduct_integerTriangularRoots_zero
import Theorems.hex_c3.hex_a1.Thm_QEC_Coding_TannerLiftedProduct_jacobiParityReindex_inl
import Theorems.hex_6f.hex_32.Thm_QEC_Coding_TannerLiftedProduct_jacobiParityReindex_inr
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
import Theorems.hex_c6.hex_37.Thm_QEC_Coding_TannerLiftedProduct_tprod_jacobi_theta_factor
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiSignedCubeSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiSignedCubeSeriesRaw
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedSquareSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalBilateralTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalTriangularThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSixProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSquareProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiThetaProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiTriangularProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalBilateralTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalTriangularThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.integerTriangularRoots_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiParityReindex_inl
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiParityReindex_inr
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q


attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiLaurentEvalOne_T
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiPowerSeriesEvalOne_X
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiPowerSeriesEvalOne_C_T

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology
set_option linter.style.haveILetI false
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution :
    jacobiPowerSeriesEvalOne JacobiTripleProductCore.lhs =
      jacobiThetaProduct := by
  letI : TopologicalSpace (LaurentPolynomial ℤ) := ⊥
  letI : DiscreteTopology (LaurentPolynomial ℤ) := ⟨rfl⟩
  letI := JacobiTripleProductCore.piTop
  have hSecond : Multipliable (fun n : ℕ =>
      1 - (-JacobiTripleProductCore.q * JacobiTripleProductCore.a) *
        (JacobiTripleProductCore.q ^ 2) ^ n) := by
    exact (JacobiTripleProductCore.factors_multipliable
      JacobiTripleProductCore.a).congr fun n => by ring
  rw [JacobiTripleProductCore.lhs]
  simp only [map_mul]
  rw [jacobiPowerSeriesEvalOne_qPochhammerInf _
      JacobiTripleProductCore.multipliable_factors,
    jacobiPowerSeriesEvalOne_qPochhammerInf _ hSecond,
    jacobiPowerSeriesEvalOne_qPochhammerInf _
      JacobiTripleProductCore.multipliable_P3_factors]
  simp only [map_pow, map_neg, map_mul,
    jacobiPowerSeriesEvalOne_X, jacobiPowerSeriesEvalOne_C_T]
  simp_rw [show ∀ n : ℕ,
      (1 : ℚ⟦X⟧) - PowerSeries.X ^ 2 * PowerSeries.X ^ (2 * n) =
        1 - PowerSeries.X ^ (2 * (n + 1)) by
          intro n
          rw [← pow_add]
          congr 2
          omega]
  simp_rw [show ∀ n : ℕ,
      (1 : ℚ⟦X⟧) - (-PowerSeries.X * 1) * PowerSeries.X ^ (2 * n) =
        1 + PowerSeries.X ^ (2 * n + 1) by
          intro n
          rw [show 2 * n + 1 = 1 + 2 * n by omega, pow_add]
          ring]
  rw [jacobiThetaProduct, tprod_jacobi_theta_factor]
  ring
end QEC.Coding.TannerLiftedProduct

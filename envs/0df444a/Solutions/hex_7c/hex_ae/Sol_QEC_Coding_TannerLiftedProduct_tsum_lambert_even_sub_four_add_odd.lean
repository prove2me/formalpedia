-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.tsum_lambert_even_sub_four_add_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T09:57:23.070744+00:00
-- url     : https://prove2.me/submissions/8a1cdd14-e407-4552-9807-2736f9ba0fdc

import Definitions.hex_86.hex_ca.Def_QEC_Coding_ExpanderCodes_JacobiTriangularProduct
import Definitions.hex_fa.hex_7e.Def_QEC_Coding_ExpanderCodes_JacobiLambertSeries
import Definitions.hex_ed.hex_74.Def_QEC_Coding_ExpanderCodes_JacobiTripleProductSpecialization
import Definitions.hex_ec.hex_51.Def_QEC_Coding_ExpanderCodes_JacobiFourSquareIdentity
import Theorems.hex_00.hex_b3.Thm_QEC_Coding_TannerLiftedProduct_jacobiLambertTerm_zero
import Theorems.hex_8c.hex_55.Thm_QEC_Coding_TannerLiftedProduct_JacobiCubeProduct_signedEuler_jtpPositiveTerm
import Theorems.hex_95.hex_37.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_FormalPowerSeries_qPochhammer_zero
import Theorems.hex_de.hex_0a.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_qBinom_succ_zero
import Theorems.hex_a5.hex_22.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_qBinom_zero_right
import Theorems.hex_ba.hex_91.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_qBinom_zero_succ
import Theorems.hex_8f.hex_09.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_qBinom_zero_zero
import Theorems.hex_3c.hex_10.Thm_QEC_Coding_TannerLiftedProduct_JacobiGeneralCore_qPochhammer_zero
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_c6.hex_98.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiGeometricSeries
import Theorems.hex_91.hex_c6.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiLambertTerm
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
import Theorems.hex_e1.hex_36.Thm_QEC_Coding_TannerLiftedProduct_jacobiLaurentEvalOne_T
import Theorems.hex_c3.hex_a1.Thm_QEC_Coding_TannerLiftedProduct_jacobiParityReindex_inl
import Theorems.hex_6f.hex_32.Thm_QEC_Coding_TannerLiftedProduct_jacobiParityReindex_inr
import Theorems.hex_84.hex_c0.Thm_QEC_Coding_TannerLiftedProduct_jacobiPowerSeriesEvalOne_C_T
import Theorems.hex_42.hex_38.Thm_QEC_Coding_TannerLiftedProduct_jacobiPowerSeriesEvalOne_X
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiCubeProduct.signedEuler_jtpPositiveTerm
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.FormalPowerSeries.qPochhammer_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.qBinom_succ_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.qBinom_zero_right
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.qBinom_zero_succ
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.qBinom_zero_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.qPochhammer_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiGeometricSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiLambertTerm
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
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiLaurentEvalOne_T
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiParityReindex_inl
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiParityReindex_inr
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiPowerSeriesEvalOne_C_T
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiPowerSeriesEvalOne_X
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q


section
namespace QEC.Coding.TannerLiftedProduct
open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology
private theorem summable_jacobiLambertTerms_comp_ge
    (g : ℕ → ℕ) (hg : ∀ n, n ≤ g n) :
    Summable (fun n : ℕ => jacobiLambertTerm (g n)) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro k
  apply summable_of_hasFiniteSupport
  refine (Finset.range (k + 1)).finite_toSet.subset ?_
  intro n hn
  simp only [Function.mem_support] at hn
  by_contra hmem
  have hnlarge : k + 1 ≤ n := by
    simpa only [Finset.mem_coe, Finset.mem_range, not_lt] using hmem
  rw [coeff_jacobiLambertTerm] at hn
  by_cases hcond : 0 < k ∧ g n ∣ k
  · have hle := Nat.le_of_dvd hcond.1 hcond.2
    have hgn := hg n
    omega
  · simp [hcond] at hn
private theorem summable_even_jacobiLambertTerms :
    Summable (fun n : ℕ => jacobiLambertTerm (2 * n)) :=
  summable_jacobiLambertTerms_comp_ge _ (by intro n; omega)
private theorem summable_odd_jacobiLambertTerms :
    Summable (fun n : ℕ => jacobiLambertTerm (2 * n + 1)) :=
  summable_jacobiLambertTerms_comp_ge _ (by intro n; omega)
private theorem summable_four_jacobiLambertTerms :
    Summable (fun n : ℕ => jacobiLambertTerm (4 * n)) :=
  summable_jacobiLambertTerms_comp_ge _ (by intro n; omega)
private theorem summable_positiveEven_jacobiLambertTerms :
    Summable (fun n : ℕ => jacobiLambertTerm (2 * (n + 1))) := by
  exact summable_jacobiLambertTerms_comp_ge _ (by intro n; omega)
private theorem summable_positiveFour_jacobiLambertTerms :
    Summable (fun n : ℕ => jacobiLambertTerm (4 * (n + 1))) := by
  exact summable_jacobiLambertTerms_comp_ge _ (by intro n; omega)
end QEC.Coding.TannerLiftedProduct
end

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution :
    (∑' n : ℕ,
        (jacobiLambertTerm (2 * (n + 1)) -
          jacobiLambertTerm (4 * (n + 1)) +
          jacobiLambertTerm (2 * n + 1))) =
      (∑' d : ℕ, jacobiLambertTerm d) -
        ∑' n : ℕ, jacobiLambertTerm (4 * n) := by
  have hcombined :=
    (summable_positiveEven_jacobiLambertTerms.hasSum.sub
      summable_positiveFour_jacobiLambertTerms.hasSum).add
      summable_odd_jacobiLambertTerms.hasSum
  rw [hcombined.tsum_eq]
  have hevenShift := summable_even_jacobiLambertTerms.tsum_eq_zero_add
  have hfourShift := summable_four_jacobiLambertTerms.tsum_eq_zero_add
  simp [jacobiLambertTerm_zero] at hevenShift hfourShift
  have hsplit := tsum_even_add_odd
    summable_even_jacobiLambertTerms
    summable_odd_jacobiLambertTerms
  rw [← hevenShift, ← hfourShift]
  linear_combination hsplit
end QEC.Coding.TannerLiftedProduct

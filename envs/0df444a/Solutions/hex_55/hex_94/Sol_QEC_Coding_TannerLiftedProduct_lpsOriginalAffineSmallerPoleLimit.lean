-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalAffineSmallerPoleLimit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T01:17:39.950819+00:00
-- url     : https://prove2.me/submissions/174dec35-3714-482b-b865-c2a04b16d7eb

import Definitions.hex_b0.hex_1c.Def_QEC_Coding_ExpanderCodes_LPSOriginalDilatedModularFunction
import Definitions.hex_2c.hex_0a.Def_QEC_Coding_ExpanderCodes_LPSOriginalExactStabilizer
import Theorems.hex_da.hex_a0.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalAffineNomeLimit
import Theorems.hex_25.hex_b6.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalAffinePolePullback
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_db.hex_51.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalJQCoefficient_analytic_zero
import Theorems.hex_99.hex_76.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalJQCoefficient_zero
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
open scoped UpperHalfPlane MatrixGroups
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (m k : ℕ) (hm : 0<m)
    (hmk : m<k) (r : ℝ) :
    Tendsto (fun τ : ℍ=>Function.Periodic.qParam 1 (τ:ℂ)^k*
      lpsOriginalJInvariant (lpsE2AffineMatrix m hm r • τ))
      UpperHalfPlane.atImInfty (𝓝 0) := by
  have hq := (UpperHalfPlane.qParam_tendsto_atImInfty
    (by norm_num : (0:ℝ)<1)).pow (k-m)
  have hK := lpsOriginalJQCoefficient_analytic_zero.continuousAt.tendsto.comp
    (lpsOriginalAffineNomeLimit m hm r)
  have h := (hq.div_const (Function.Periodic.qParam 1 (r:ℂ))).mul hK
  rw [lpsOriginalJQCoefficient_zero] at h
  have hs : Tendsto (fun τ : ℍ=>Function.Periodic.qParam 1 (τ:ℂ)^(k-m)/
      Function.Periodic.qParam 1 (r:ℂ)*lpsOriginalJQCoefficient
        (Function.Periodic.qParam 1 ((lpsE2AffineMatrix m hm r • τ:ℍ):ℂ)))
      UpperHalfPlane.atImInfty (𝓝 0) := by
    simpa only [zero_pow (Nat.sub_pos_of_lt hmk).ne',zero_div,zero_mul,Function.comp_def] using h
  exact hs.congr fun τ=>(lpsOriginalAffinePolePullback m k hm hmk.le r τ).symm
end QEC.Coding.TannerLiftedProduct

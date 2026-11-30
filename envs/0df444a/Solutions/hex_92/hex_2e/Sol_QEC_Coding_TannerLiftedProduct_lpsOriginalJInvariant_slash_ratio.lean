-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalJInvariant_slash_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:18:09.084204+00:00
-- url     : https://prove2.me/submissions/3eff519b-5e70-4ac9-b2a1-22e2e6602cfe

import Definitions.hex_8e.hex_42.Def_QEC_Coding_ExpanderCodes_LPSOriginalModularFunction
import Definitions.hex_ca.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSEisensteinDifference
import Definitions.hex_b0.hex_1c.Def_QEC_Coding_ExpanderCodes_LPSOriginalDilatedModularFunction
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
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
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular Pointwise
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (M : GL (Fin 2) ℝ)
    (hM : 0<M.det.val) (τ : ℍ) :
    (M.det.val:ℂ)^2 * ((ModularForm.E₄:ℍ→ℂ) ∣[(4:ℤ)] M) τ^3 /
      ((CuspForm.discriminant:ℍ→ℂ) ∣[(12:ℤ)] M) τ = lpsOriginalJInvariant (M•τ) := by
  have hd : (M.det.val:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hM.ne'
  simp only [ModularForm.slash_apply,UpperHalfPlane.σ,hM,if_pos,abs_of_pos hM,
    Int.reduceSub,Int.reduceNeg,zpow_neg,zpow_ofNat,lpsOriginalJInvariant,
    ContinuousAlgEquiv.refl_apply]
  change (M.det.val:ℂ)^2 * (ModularForm.E₄ (M•τ) * (M.det.val:ℂ)^3 *
    ((UpperHalfPlane.denom M τ)^4)⁻¹)^3 /
    (ModularForm.discriminant (M•τ)*(M.det.val:ℂ)^11*((UpperHalfPlane.denom M τ)^12)⁻¹)=_
  field_simp [hd,UpperHalfPlane.denom_ne_zero M τ,ModularForm.discriminant_ne_zero (M•τ)]
end QEC.Coding.TannerLiftedProduct

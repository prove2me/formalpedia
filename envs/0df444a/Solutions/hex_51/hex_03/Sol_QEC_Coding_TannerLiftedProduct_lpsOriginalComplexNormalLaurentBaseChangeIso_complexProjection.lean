-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalComplexNormalLaurentBaseChangeIso_complexProjection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T07:14:09.040194+00:00
-- url     : https://prove2.me/submissions/ac1a1cc7-5890-48fa-bd6d-22c62885237e

import Definitions.hex_32.hex_cc.Def_QEC_Coding_ExpanderCodes_LPSOriginalComplexNormalCharts
import Definitions.hex_88.hex_28.Def_QEC_Coding_AlgebraicGeometry_Schemes_ChartBaseChange
import Definitions.hex_00.hex_88.Def_QEC_Coding_ExpanderCodes_LPSOriginalNormalizationBaseChange
import Theorems.hex_17.hex_67.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalLaurentNormalizationAffineBaseChangeIso_constantRingHomProjection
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
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N : ℕ) [NeZero N] (hN : 0 < N) :
    (lpsOriginalComplexNormalLaurentBaseChangeIso N hN).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (lpsOriginalComplexLaurentConstantRingHom N hN)) := by
  simpa only [lpsOriginalComplexNormalLaurentBaseChangeIso, Iso.trans_hom, Category.assoc,
    pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id] using
    (lpsOriginalLaurentNormalizationAffineBaseChangeIso_constantRingHomProjection N hN)
end QEC.Coding.TannerLiftedProduct

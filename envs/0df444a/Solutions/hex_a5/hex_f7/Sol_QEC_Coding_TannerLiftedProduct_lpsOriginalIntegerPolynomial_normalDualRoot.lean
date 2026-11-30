-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerPolynomial_normalDualRoot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T09:03:35.353403+00:00
-- url     : https://prove2.me/submissions/50ca7cf4-fdd5-46b2-8ee3-71a64a07a342

import Definitions.hex_0a.hex_39.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeIntegralHeckeRelation
import Definitions.hex_c5.hex_1b.Def_QEC_Coding_ExpanderCodes_LPSOriginalGaussSpecialFiber
import Definitions.hex_9d.hex_37.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegralDualRelation
import Theorems.hex_35.hex_8b.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerNormalJ_generated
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
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N : ℕ) [NeZero N] (hN : 0 < N) :
    (lpsOriginalIntegerPolynomial N hN).eval₂
      (lpsOriginalIntegerFrickeCoefficientMap N hN)
      (lpsOriginalIntegerNormalJ N hN) = 0 := by
  let := lpsOriginalJFractionEmbeddingQ.toAlgebra
  let := (lpsOriginalIntegerBaseToGeneratedField N hN).toAlgebra
  let f := (integralClosure (Polynomial ℤ)
    (lpsOriginalGeneratedFunctionFieldQ N hN)).val.toRingHom
  have hc : f.comp (lpsOriginalIntegerFrickeCoefficientMap N hN) =
      Polynomial.eval₂RingHom (Int.castRingHom _) (lpsOriginalRationalJNElement N hN) := by
    apply Polynomial.ringHom_ext
    · intro z
      have hz : Polynomial.C z = (z : Polynomial ℤ) := by simp
      rw [hz,map_intCast,map_intCast]
    · simp only [RingHom.comp_apply,lpsOriginalIntegerFrickeCoefficientMap,
        Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
      rfl
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext h
  apply hf
  rw [Polynomial.hom_eval₂,map_zero,hc]
  change (lpsOriginalIntegerPolynomial N hN).eval₂
    (Polynomial.eval₂RingHom (Int.castRingHom _) (lpsOriginalRationalJNElement N hN))
    (lpsOriginalIntegerNormalJ N hN).val = 0
  rw [lpsOriginalIntegerNormalJ_generated]
  exact lpsOriginalIntegerPolynomial_frickeSwappedRoot N hN
end QEC.Coding.TannerLiftedProduct

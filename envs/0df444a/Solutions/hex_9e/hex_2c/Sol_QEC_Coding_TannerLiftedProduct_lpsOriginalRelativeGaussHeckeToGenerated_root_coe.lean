-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussHeckeToGenerated_root_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T10:25:57.201163+00:00
-- url     : https://prove2.me/submissions/544e13ef-8911-4da7-af3f-55490724b45e

import Definitions.hex_92.hex_93.Def_QEC_Coding_ExpanderCodes_LPSOriginalGaussResidueCoordinate
import Definitions.hex_78.hex_98.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeRelativeMinpoly
import Definitions.hex_5b.hex_3f.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussNormalization
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_fd.hex_7e.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalPrimeRelativeAdjoinRootEquiv_root_coe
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
    (N p : ℕ) [NeZero N] [NeZero p] [NeZero (N*p)] [Fact p.Prime]
    (hNp : p.Coprime N) (h4N : 4 ∣ N) (hN : 0 < N) :
    letI := lpsOriginalJFractionEmbeddingQ.toAlgebra
    ((lpsOriginalRelativeGaussHeckeToGenerated N p hNp h4N hN
      (AdjoinRoot.root (lpsOriginalRelativeGaussHeckePolynomial N hN p))).val) =
      lpsOriginalJNInFractionField (N*p)
        (Nat.mul_pos hN (Fact.out : p.Prime).pos) := by
  let := lpsOriginalJFractionEmbeddingQ.toAlgebra
  let K := lpsOriginalGeneratedFunctionFieldQ N hN
  let P := lpsOriginalRelativeGaussHeckePolynomial N hN p
  let Q := lpsOriginalPrimeRelativeModularPolynomial N p hN (Fact.out : p.Prime).pos
  have h : Associated ((P.map (lpsOriginalGaussAffineToGenerated N hN p)).map
      (RingEquiv.refl K).toRingHom) Q :=
    Associated.of_eq (by simpa using (lpsOriginalRelativeGaussHeckePolynomial_fraction N p hN))
  change ((lpsOriginalPrimeRelativeAdjoinRootEquiv N p hNp h4N hN
    (AdjoinRoot.map (RingEquiv.refl K).toRingHom
      (P.map (lpsOriginalGaussAffineToGenerated N hN p)) Q h.symm.dvd
      (AdjoinRoot.map (lpsOriginalGaussAffineToGenerated N hN p) P
        (P.map (lpsOriginalGaussAffineToGenerated N hN p)) dvd_rfl
        (AdjoinRoot.root P)))).val) = _
  rw [AdjoinRoot.map_root,AdjoinRoot.map_root]
  exact lpsOriginalPrimeRelativeAdjoinRootEquiv_root_coe N p hNp h4N hN
end QEC.Coding.TannerLiftedProduct

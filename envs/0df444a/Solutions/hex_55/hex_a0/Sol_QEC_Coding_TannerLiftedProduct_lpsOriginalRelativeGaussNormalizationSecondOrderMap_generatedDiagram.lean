-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationSecondOrderMap_generatedDiagram
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T11:33:18.03819+00:00
-- url     : https://prove2.me/submissions/db479aed-5dcd-4634-8081-97e64582c2bc

import Definitions.hex_ed.hex_6d.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussSecondUnits
import Definitions.hex_23.hex_08.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussSecondOrderMap
import Theorems.hex_42.hex_07.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRelativeGaussNormalizationSecondOrderMap_root
import Theorems.hex_11.hex_46.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRelativeGaussNormalizationSecondOrderMap_j
import Theorems.hex_de.hex_81.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalGaussAffineToGenerated_j
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_da.hex_d5.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalGaussAffineToGenerated_root
import Theorems.hex_b5.hex_06.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRationalFrickeLevelPullback_eq_hecke
import Theorems.hex_67.hex_7d.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRationalHeckePullback_coe
import Theorems.hex_12.hex_fc.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRelativeGaussNormalizationRoot_coe
import Theorems.hex_56.hex_69.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRelativeGaussNormalizationSecondJ_coe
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
    (hNp : p.Coprime N) (h4N : 4 ∣ N) (hN : 0 < N) (hpN : ¬ p ∣ N) :
    letI := lpsOriginalJFractionEmbeddingQ.toAlgebra
    ∀ a : LPSOriginalGaussAffineOrder N hN p,
      (lpsOriginalRelativeGaussNormalizationSecondOrderMap N p hNp h4N hN hpN a).val =
        lpsOriginalRationalFrickeLevelPullback N (N*p) (dvd_mul_right N p) h4N hN
          (Nat.mul_pos hN (Fact.out : p.Prime).pos)
          (lpsOriginalGaussAffineToGenerated N hN p a) := by
  let := lpsOriginalJFractionEmbeddingQ.toAlgebra
  let A := LPSOriginalGaussBase p
  let B := LPSOriginalRelativeGaussHeckeOrder N hN p
  let L := lpsOriginalGeneratedFunctionFieldQ (N*p)
    (Nat.mul_pos hN (Fact.out : p.Prime).pos)
  let : Algebra A L := ((lpsOriginalRelativeGaussHeckeToGenerated N p hNp h4N hN).comp
    (algebraMap A B)).toAlgebra
  let : (lpsOriginalGaussPrime p).IsPrime := lpsOriginalGaussPrime_isPrime p
  let v : LPSOriginalRelativeGaussNormalization N p hNp h4N hN →+* L :=
    (integralClosure A L).val.toRingHom
  let f := v.comp (lpsOriginalRelativeGaussNormalizationSecondOrderMap N p hNp h4N hN hpN)
  let g := (lpsOriginalRationalHeckePullback N p hN (Fact.out : p.Prime).pos h4N).comp
    (lpsOriginalGaussAffineToGenerated N hN p)
  have h : f = g := by
    apply AdjoinRoot.ringHom_ext
    · apply IsLocalization.ringHom_ext (lpsOriginalGaussPrime p).primeCompl
      apply Polynomial.ringHom_ext
      · intro z
        simp
      · apply Subtype.ext
        change (lpsOriginalRelativeGaussNormalizationSecondOrderMap N p hNp h4N hN hpN
          (AdjoinRoot.of (lpsOriginalGaussPolynomial N hN p)
            (algebraMap (Polynomial ℤ) (LPSOriginalGaussBase p) Polynomial.X))).val.val =
          (lpsOriginalRationalHeckePullback N p hN (Fact.out : p.Prime).pos h4N
            (lpsOriginalGaussAffineToGenerated N hN p
              (AdjoinRoot.of (lpsOriginalGaussPolynomial N hN p)
                (algebraMap (Polynomial ℤ) (LPSOriginalGaussBase p) Polynomial.X)))).val
        rw [lpsOriginalRelativeGaussNormalizationSecondOrderMap_j,
          lpsOriginalRelativeGaussNormalizationSecondJ_coe,
          lpsOriginalRationalHeckePullback_coe,lpsOriginalGaussAffineToGenerated_j,
          lpsOriginalDilationFractionPullback_j]
    · apply Subtype.ext
      change (lpsOriginalRelativeGaussNormalizationSecondOrderMap N p hNp h4N hN hpN
        (AdjoinRoot.root (lpsOriginalGaussPolynomial N hN p))).val.val =
        (lpsOriginalRationalHeckePullback N p hN (Fact.out : p.Prime).pos h4N
          (lpsOriginalGaussAffineToGenerated N hN p
            (AdjoinRoot.root (lpsOriginalGaussPolynomial N hN p)))).val
      rw [lpsOriginalRelativeGaussNormalizationSecondOrderMap_root,
        lpsOriginalRelativeGaussNormalizationRoot_coe,
        lpsOriginalRationalHeckePullback_coe,lpsOriginalGaussAffineToGenerated_root,
        lpsOriginalDilationFractionPullback_jN]
  intro a
  rw [lpsOriginalRationalFrickeLevelPullback_eq_hecke]
  exact RingHom.congr_fun h a
end QEC.Coding.TannerLiftedProduct

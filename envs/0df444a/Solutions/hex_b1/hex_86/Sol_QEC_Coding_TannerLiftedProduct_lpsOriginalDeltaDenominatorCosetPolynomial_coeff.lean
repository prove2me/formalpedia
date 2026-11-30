-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalDeltaDenominatorCosetPolynomial_coeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T01:50:21.258592+00:00
-- url     : https://prove2.me/submissions/de177c8f-5f43-402c-be56-e67e169767ea

import Definitions.hex_14.hex_b3.Def_QEC_Coding_ExpanderCodes_LPSOriginalMeromorphicDegreeBound
import Definitions.hex_07.hex_a4.Def_QEC_Coding_ExpanderCodes_LPSOriginalJNormalization
import Mathlib.Algebra.Polynomial.BigOperators
import Definitions.hex_60.hex_36.Def_QEC_Coding_ExpanderCodes_LPSOriginalHolomorphicIntegral
import Theorems.hex_85.hex_da.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRestrictedDelta_coset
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
open Filter Topology Set
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N : ℕ) [NeZero N] (k : ℕ) (A : LPSOriginalMeromorphicLevelForm N k) (τ : ℍ) :
    (lpsOriginalMeromorphicRatioCosetPolynomial N k A
      (lpsOriginalMeromorphicDeltaPowerAtLevel N k) τ).coeff
      (Nat.card (LPSOriginalMeromorphicCosets N)) =
        (-1 : ℂ)^(Nat.card (LPSOriginalMeromorphicCosets N)) *
          ModularForm.discriminant τ^(k * Nat.card (LPSOriginalMeromorphicCosets N)) := by
  classical
  let := Fintype.ofFinite (LPSOriginalMeromorphicCosets N)
  let B := lpsOriginalMeromorphicDeltaPowerAtLevel N k
  let f := fun q : LPSOriginalMeromorphicCosets N =>
    Polynomial.C (SlashInvariantForm.quotientFunc A q τ) -
      Polynomial.X * Polynomial.C (SlashInvariantForm.quotientFunc B q τ)
  have hd (q : LPSOriginalMeromorphicCosets N) (_ : q ∈ Finset.univ) :
      (f q).natDegree ≤ 1 := by
    dsimp only [f]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hcoef (q : LPSOriginalMeromorphicCosets N) :
      (f q).coeff 1 = -ModularForm.discriminant τ^k := by
    dsimp only [f]
    rw [Polynomial.coeff_sub,Polynomial.coeff_C,Polynomial.coeff_X_mul]
    simp only [one_ne_zero,if_false,Polynomial.coeff_C_zero,zero_sub]
    rw [lpsOriginalRestrictedDelta_coset]
  have hc := Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ) f 1 hd
  change (∏ q : LPSOriginalMeromorphicCosets N, f q).coeff _ = _
  rw [Nat.card_eq_fintype_card]
  calc
    _ = ∏ q : LPSOriginalMeromorphicCosets N, (f q).coeff 1 := by
      simpa only [Finset.card_univ,mul_one] using hc
    _ = (-ModularForm.discriminant τ^k)^Fintype.card (LPSOriginalMeromorphicCosets N) := by
      simp only [hcoef,Finset.prod_const,Finset.card_univ]
    _ = _ := by rw [neg_eq_neg_one_mul,mul_pow,← pow_mul]
end QEC.Coding.TannerLiftedProduct

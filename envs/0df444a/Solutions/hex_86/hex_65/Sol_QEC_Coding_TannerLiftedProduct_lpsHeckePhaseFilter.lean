-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsHeckePhaseFilter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T22:27:46.689957+00:00
-- url     : https://prove2.me/submissions/388dead9-efed-4a52-8be2-29ec51f14cf6

import Definitions.hex_64.hex_01.Def_QEC_Coding_ExpanderCodes_LPSCuspHecke
import Definitions.hex_5f.hex_5a.Def_QEC_Coding_ExpanderCodes_LPSHeckePolynomial
import Definitions.hex_db.hex_12.Def_QEC_Coding_ExpanderCodes_LPSHeckeCoefficients
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_fe.hex_73.Thm_QEC_Coding_TannerLiftedProduct_lpsChar_inflate
import Theorems.hex_5a.hex_81.Thm_QEC_Coding_TannerLiftedProduct_lpsChar_mask_sum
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
open scoped UpperHalfPlane ModularForm MatrixGroups Manifold
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (∑ j : Fin p,ZMod.stdAddChar (j.val:ZMod p)^n)=if p∣n then (p:ℂ) else 0 := by
  have h := lpsChar_mask_sum p 1 (n:ℤ)
  simp only [Nat.cast_one,one_mul,Int.cast_natCast,ZMod.natCast_eq_zero_iff] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro j _
  have he := lpsChar_inflate p 1 ((j.val:ℤ)*(n:ℤ))
  simp only [Nat.cast_one,one_mul] at he
  rw [he]
  have hc := AddChar.map_nsmul_eq_pow (ZMod.stdAddChar (N:=p)) n (j.val:ZMod p)
  simpa only [nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,mul_comm] using hc.symm
end QEC.Coding.TannerLiftedProduct

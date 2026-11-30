-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsCuspHecke_primePower_eigenBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T13:07:59.459203+00:00
-- url     : https://prove2.me/submissions/ccdc4d43-435b-43c4-88b5-73b3911a4030

import Definitions.hex_c5.hex_32.Def_QEC_Coding_ExpanderCodes_LPSHeckePeterssonAdjunction
import Definitions.hex_e2.hex_37.Def_QEC_Coding_ExpanderCodes_LPSCongruenceFiniteDimension
import Definitions.hex_c8.hex_63.Def_QEC_Coding_ExpanderCodes_LPSCuspPeterssonPositive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Definitions.hex_60.hex_48.Def_QEC_Coding_ExpanderCodes_LPSCuspHeckeRealSpectrum
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_ce.hex_1b.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePrimePowerLinearMap_eq_polynomial
import Theorems.hex_5a.hex_81.Thm_QEC_Coding_TannerLiftedProduct_lpsHorocyclePoint_im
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
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHorocyclePoint_im
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Polynomial
open scoped UpperHalfPlane ModularForm MatrixGroups
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hNp : p.Coprime N) {I : Type*} [Fintype I]
    (b : Module.Basis I ℂ
      (CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2))
    (eigenvalue : I→ℝ) (hb : ∀i,lpsCuspHeckeLinearMap N p hNp (b i)=(eigenvalue i:ℂ) • b i)
    (r : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    lpsHeckePrimePowerLinearMap N p hNp r f =
      ∑i,(b.repr f i*(lpsHeckePolynomial ℂ (p:ℂ) r).eval (eigenvalue i:ℂ)) • b i := by
  classical
  have hi (i : I) : lpsHeckePrimePowerLinearMap N p hNp r (b i) =
      (lpsHeckePolynomial ℂ (p:ℂ) r).eval (eigenvalue i:ℂ) • b i := by
    rw [lpsHeckePrimePowerLinearMap_eq_polynomial]
    change (aeval (lpsCuspHeckeLinearMap N p hNp) (lpsHeckePolynomial ℂ (p:ℂ) r)) (b i)=_
    exact Module.End.aeval_apply_of_mem_apply_eq_smul (hb i)
  calc
    _ = lpsHeckePrimePowerLinearMap N p hNp r (∑i,b.repr f i • b i) := by rw [b.sum_repr]
    _ = ∑i,b.repr f i • lpsHeckePrimePowerLinearMap N p hNp r (b i) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := by simp_rw [hi,smul_smul]
end QEC.Coding.TannerLiftedProduct

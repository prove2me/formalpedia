-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.summable_exp_integer_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T21:39:58.809473+00:00
-- url     : https://prove2.me/submissions/d6badf56-3a03-4a7a-a0dd-feb1926a3691

import Definitions.hex_6f.hex_7d.Def_QEC_Coding_ExpanderCodes_LPSTraceTheta
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ModularForms.QExpansion
import Definitions.hex_0e.hex_e0.Def_QEC_Coding_ExpanderCodes_LPSAnalyticTheta
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped UpperHalfPlane Manifold
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun z : ℤ =>
      Complex.exp (Real.pi * Complex.I * (z : ℂ) ^ 2 * τ)) := by
  simpa [jacobiTheta₂_term] using
    (hasSum_jacobiTheta₂_term 0 hτ).summable
end QEC.Coding.TannerLiftedProduct

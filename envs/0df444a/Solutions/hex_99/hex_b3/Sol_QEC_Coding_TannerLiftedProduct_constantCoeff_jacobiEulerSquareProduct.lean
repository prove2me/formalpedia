-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSquareProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T21:57:59.916391+00:00
-- url     : https://prove2.me/submissions/c82f4a30-bfba-40db-9523-74d48b360cae

import Definitions.hex_17.hex_5b.Def_QEC_Coding_ExpanderCodes_FourSquareTheta
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Definitions.hex_7f.hex_ac.Def_QEC_Coding_ExpanderCodes_JacobiThetaProduct
import Theorems.hex_6e.hex_62.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiThetaProduct
import Theorems.hex_d2.hex_d4.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalIntegerThetaSeries
import Theorems.hex_55.hex_30.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalIntegerThetaSeries
import Theorems.hex_4f.hex_1b.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiEulerSixProduct
import Theorems.hex_cb.hex_80.Thm_QEC_Coding_TannerLiftedProduct_multipliable_jacobiEulerSquareFactor
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q


attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiThetaProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSixProduct

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution :
    PowerSeries.constantCoeff jacobiEulerSquareProduct = 1 := by
  rw [jacobiEulerSquareProduct]
  calc
    PowerSeries.constantCoeff
        (∏' n : ℕ, ((1 : ℚ⟦X⟧) - PowerSeries.X ^ (n + 1)) ^ 2) =
      ∏' n : ℕ, PowerSeries.constantCoeff
        (((1 : ℚ⟦X⟧) - PowerSeries.X ^ (n + 1)) ^ 2) :=
      multipliable_jacobiEulerSquareFactor.map_tprod
        (PowerSeries.constantCoeff (R := ℚ))
        (PowerSeries.WithPiTopology.continuous_constantCoeff ℚ)
    _ = 1 := by simp
end QEC.Coding.TannerLiftedProduct

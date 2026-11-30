-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsInt_mod_eight_four_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T03:06:04.303608+00:00
-- url     : https://prove2.me/submissions/dc4ca936-59d2-4068-8a53-3d14c47bce50

import Definitions.hex_b1.hex_11.Def_QEC_Coding_ExpanderCodes_LPSCharacterEisensteinCusps
import Definitions.hex_47.hex_0e.Def_QEC_Coding_ExpanderCodes_LPSCharacterEisensteinDilation
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_9e.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2TwistModularForm_apply
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (C : ℤ) : C%8=4 ↔ (4:ℤ)∣C ∧ ¬(8:ℤ)∣C := by
  simp only [Int.dvd_iff_emod_eq_zero]
  omega
end QEC.Coding.TannerLiftedProduct

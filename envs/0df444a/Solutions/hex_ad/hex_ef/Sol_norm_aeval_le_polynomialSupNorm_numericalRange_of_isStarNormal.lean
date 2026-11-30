-- Prove2me | solution 1 for norm_aeval_le_polynomialSupNorm_numericalRange_of_isStarNormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:47:00.655605+00:00
-- url     : https://prove2.me/submissions/65a49c7f-25ed-494e-ac86-1cb8ac31c4cc

import Definitions.hex_ec.hex_90.Def_Operator_Crouzeix_PolynomialBound
import Definitions.hex_40.hex_9b.Def_Operator_NumericalRange_RadiusNormal
import Definitions.hex_09.hex_c3.Def_Operator_SpectralSet_Normal
import Definitions.hex_d0.hex_86.Def_Operator_Crouzeix_NormalPolynomialBound
import Theorems.hex_5c.hex_6c.Thm_isBounded_numericalRange
import Theorems.hex_c2.hex_50.Thm_norm_aeval_le_polynomialSupNorm_of_isStarNormal
import Theorems.hex_31.hex_dc.Thm_polynomialSupNorm_closure_numericalRange
import Theorems.hex_4a.hex_a7.Thm_spectrum_subset_closure_numericalRange


set_option autoImplicit false
open Complex Set
open scoped InnerProductSpace Polynomial
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) [IsStarNormal A] (p : ℂ[X]) :
    ‖Polynomial.aeval A p‖ ≤ polynomialSupNorm p (numericalRange A) := by
  rw [← polynomialSupNorm_closure_numericalRange A p]
  exact
    norm_aeval_le_polynomialSupNorm_of_isStarNormal A
      (isBounded_numericalRange A).isCompact_closure
      (spectrum_subset_closure_numericalRange A) p

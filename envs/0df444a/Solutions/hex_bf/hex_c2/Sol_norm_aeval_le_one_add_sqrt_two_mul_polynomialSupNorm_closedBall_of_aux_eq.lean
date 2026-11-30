-- Prove2me | solution 1 for norm_aeval_le_one_add_sqrt_two_mul_polynomialSupNorm_closedBall_of_aux_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:41:55.304795+00:00
-- url     : https://prove2.me/submissions/83b6d705-2357-42a4-9fae-d213bc1dcd1d

import Definitions.hex_b2.hex_68.Def_Operator_Crouzeix_CircleKernel
import Definitions.hex_1b.hex_7e.Def_Operator_Crouzeix_DoubleLayer
import Definitions.hex_8f.hex_f5.Def_Operator_Crouzeix_DoubleLayerIntegral
import Definitions.hex_77.hex_98.Def_Operator_Crouzeix_SymmetrizedBound
import Definitions.hex_0d.hex_d6.Def_Operator_Crouzeix_VonNeumann
import Definitions.hex_f3.hex_5e.Def_Operator_Crouzeix_CircleCauchy
import Definitions.hex_bd.hex_0b.Def_Operator_NumericalRange_Bounded
import Definitions.hex_ed.hex_f2.Def_Operator_Crouzeix_SymmetrizedAuxiliary
import Definitions.hex_03.hex_b8.Def_Operator_Crouzeix_CircleProduct
import Definitions.hex_75.hex_74.Def_Operator_Crouzeix_Palencia
import Definitions.hex_8b.hex_e8.Def_Operator_Crouzeix_CircleAuxiliary
import Definitions.hex_c6.hex_81.Def_Operator_Crouzeix_CircleSymmetrized
import Theorems.hex_0a.hex_69.Thm_norm_aeval_add_star_crouzeixPolynomialAuxiliaryOperator_ball_le
import Theorems.hex_24.hex_90.Thm_norm_aeval_mul_le_polynomialSupNorm_sq_of_auxiliary_eq_eval_zero_smul_one
import Theorems.hex_5b.hex_e1.Thm_norm_le_one_add_sqrt_two_mul_of_auxiliary_bounds


set_option autoImplicit false
open Complex Polynomial spectrum
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) {R : ℝ} (hR : ‖A‖ < R) (p : ℂ[X])
    (hG : crouzeixPolynomialAuxiliaryOperator A
        (SmoothJordanDomain.ball 0 R ((norm_nonneg A).trans_lt hR)) p =
      star (p.eval 0) • (1 : E →L[ℂ] E)) :
    ‖aeval A p‖ ≤ (1 + Real.sqrt 2) * polynomialSupNorm p (Metric.closedBall (0 : ℂ) R) :=
  norm_le_one_add_sqrt_two_mul_of_auxiliary_bounds (aeval A p) _
    (norm_aeval_add_star_crouzeixPolynomialAuxiliaryOperator_ball_le A hR p)
    (norm_aeval_mul_le_polynomialSupNorm_sq_of_auxiliary_eq_eval_zero_smul_one A
      ((norm_nonneg A).trans_lt hR) hR.le p _ hG)

-- Prove2me | solution 1 for norm_aeval_le_one_add_sqrt_two_mul_polynomialSupNorm_closedBall_of_norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:49:57.991233+00:00
-- url     : https://prove2.me/submissions/cb2a966e-c620-4a64-97f5-5981f661148c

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
import Theorems.hex_bf.hex_c2.Thm_norm_aeval_le_one_add_sqrt_two_mul_polynomialSupNorm_closedBall_of_aux_eq
import Theorems.hex_4e.hex_6b.Thm_crouzeixPolynomialAuxiliaryOperator_ball_eq_eval_zero_smul_one


set_option autoImplicit false
open Complex Polynomial spectrum
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) {R : ℝ} (hR : ‖A‖ < R) (p : ℂ[X]) :
    ‖aeval A p‖ ≤ (1 + Real.sqrt 2) * polynomialSupNorm p (Metric.closedBall (0 : ℂ) R) :=
  norm_aeval_le_one_add_sqrt_two_mul_polynomialSupNorm_closedBall_of_aux_eq A hR p
    (crouzeixPolynomialAuxiliaryOperator_ball_eq_eval_zero_smul_one A hR p)

-- Prove2me | solution 1 for norm_aeval_add_star_le_two_mul_polynomialSupNorm_of_representation_of_norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:39:33.347584+00:00
-- url     : https://prove2.me/submissions/e12fc222-5f93-403f-9d83-8e2f64e40f87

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
import Theorems.hex_e8.hex_8e.Thm_norm_aeval_add_star_le_two_mul_polynomialSupNorm_of_representation
import Theorems.hex_81.hex_bf.Thm_closure_numericalRange_subset_ball_of_norm_lt
import Theorems.hex_06.hex_46.Thm_intervalIntegral_deriv_circleMap_smul_resolvent_eq

set_option autoImplicit false
open Complex Polynomial spectrum
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) {R : ℝ} (hR : ‖A‖ < R) (p : ℂ[X]) (G : E →L[ℂ] E)
    (hrep : aeval A p + star G = (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
      p.eval (circleMap 0 R t) •
        ((-I * deriv (circleMap 0 R) t) • resolvent A (circleMap 0 R t) +
          ContinuousLinearMap.adjoint
            ((-I * deriv (circleMap 0 R) t) • resolvent A (circleMap 0 R t)))) :
    ‖aeval A p + star G‖ ≤ 2 * polynomialSupNorm p (Metric.closedBall (0 : ℂ) R) :=
  norm_aeval_add_star_le_two_mul_polynomialSupNorm_of_representation A
    ((norm_nonneg A).trans hR.le) (closure_numericalRange_subset_ball_of_norm_lt A hR) p G hrep
    (intervalIntegral_deriv_circleMap_smul_resolvent_eq A hR)

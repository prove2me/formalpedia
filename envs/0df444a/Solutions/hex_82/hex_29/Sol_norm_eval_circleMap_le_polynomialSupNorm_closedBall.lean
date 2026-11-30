-- Prove2me | solution 1 for norm_eval_circleMap_le_polynomialSupNorm_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:32:56.842597+00:00
-- url     : https://prove2.me/submissions/2b9f3318-a861-4220-b684-3a18cee5b082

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
import Theorems.hex_87.hex_37.Thm_bddAbove_norm_eval_image_of_isCompact
import Theorems.hex_35.hex_83.Thm_norm_eval_le_polynomialSupNorm


set_option autoImplicit false
open Complex Polynomial spectrum
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution (p : ℂ[X]) (c : ℂ) {R : ℝ}
    (hR : 0 ≤ R) (t : ℝ) :
    ‖p.eval (circleMap c R t)‖ ≤ polynomialSupNorm p (Metric.closedBall c R) :=
  norm_eval_le_polynomialSupNorm p
    (bddAbove_norm_eval_image_of_isCompact p (isCompact_closedBall c R))
    (circleMap_mem_closedBall c hR t)

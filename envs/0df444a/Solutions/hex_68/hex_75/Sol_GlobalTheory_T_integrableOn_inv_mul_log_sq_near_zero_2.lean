-- Prove2me | solution 2 for GlobalTheory.T.integrableOn_inv_mul_log_sq_near_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:46:50.918374+00:00
-- url     : https://prove2.me/submissions/87559c33-5b5a-44ac-99f9-56b7ca1f1672

import Mathlib
import Definitions.hex_c7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnInvMulLogSqNearZero
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_12.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnInvMulLogSqNearZeroStatement
import Theorems.hex_38.hex_f6.Thm_GlobalTheory_GoodTop_integrableOn_inv_mul_log_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : IntegrableOn (fun t : ℝ => t * (t * |Real.log t|)⁻¹ ^ 2) (Set.Ioc 0 (1 / 2)) := by
  first | exact @GlobalTheory.GoodTop.integrableOn_inv_mul_log_sq | exact GlobalTheory.GoodTop.integrableOn_inv_mul_log_sq | (intros; apply GlobalTheory.GoodTop.integrableOn_inv_mul_log_sq <;> assumption)
end _root_.GlobalTheory.T

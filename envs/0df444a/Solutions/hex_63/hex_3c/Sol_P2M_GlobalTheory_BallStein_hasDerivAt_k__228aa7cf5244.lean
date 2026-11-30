-- Prove2me | solution 1 for P2M_GlobalTheory_BallStein_hasDerivAt_k__228aa7cf5244
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:47.402159+00:00
-- url     : https://prove2.me/submissions/bb743cdd-2de1-4266-8761-f1dc32a35825

import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_b0.hex_bc.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_OfRealNormSqSumMul
import Definitions.hex_dc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallExistsEtaleSteinExhaustion
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.BallStein
variable {n : ℕ}
namespace GlobalTheory.BallStein
theorem _root_.solution (r t : ℝ) (ht : t < r ^ 2) :
    HasDerivAt (fun t : ℝ => ((r ^ 2 - t) ^ 2)⁻¹) (2 * (r ^ 2 - t) / ((r ^ 2 - t) ^ 2) ^ 2) t := by
  have hne : (r ^ 2 - t) ^ 2 ≠ 0 := by
    have : r ^ 2 - t ≠ 0 := by linarith
    positivity
  have h1 := (((hasDerivAt_id t).const_sub (r ^ 2)).pow 2).inv hne
  refine h1.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  norm_num
end GlobalTheory.BallStein

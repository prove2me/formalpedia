-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.ann_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:51.430116+00:00
-- url     : https://prove2.me/submissions/09b6b74c-434f-4df8-a80f-5dd65c3b76e0

import Definitions.hex_9d.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfF
import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
import Theorems.hex_34.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_ann_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (ε : ℝ) : IsCompact (ann (n := n) ε) := by
  refine (isCompact_closedBall (0 : V n) (2 * ε)).of_isClosed_subset (ann_closed ε) ?_
  intro y hy
  have hy' : ε ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ε := hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hy'.2
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE

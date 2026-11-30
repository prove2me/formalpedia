-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks.tFac_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:26:23.539339+00:00
-- url     : https://prove2.me/submissions/7d07b8e5-9656-4eae-842a-7ab35f4822a1

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_de.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_InterpolationPeaks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open MeasureTheory Topology
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (E)
variable {E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks
theorem _root_.solution {X : Data E r} (Xa : ArchInM X) : 0 ≤ tFac Xa ∧ tFac Xa * Xa.rr ≤ 2 * Xa.T := by
  have h1 := Xa.frame_theta_weight_pos
  have h2 := Xa.frame_theta_const_pos
  refine ⟨by unfold tFac; positivity, ?_⟩
  rw [mul_comm]; exact Xa.rr_le
end GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks

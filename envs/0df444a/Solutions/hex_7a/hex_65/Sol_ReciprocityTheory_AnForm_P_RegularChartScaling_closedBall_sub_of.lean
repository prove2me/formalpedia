-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.closedBall_sub_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:17:28.087952+00:00
-- url     : https://prove2.me/submissions/d0a07cf6-d998-4163-b337-b52516ad71f5

import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution {z : Fin D → ℂ} {r s R : ℝ} (hz : z ∈ ball (0 : Fin D → ℂ) r)
    (hs : s ≤ R - r) : closedBall z s ⊆ ball 0 R := by
  intro x hx
  rw [mem_closedBall_iff_norm] at hx
  rw [mem_ball_zero_iff] at hz ⊢
  have := norm_sub_norm_le x z
  linarith
end ReciprocityTheory.AnForm.P.RegularChartScaling

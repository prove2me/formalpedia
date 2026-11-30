-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.pmo_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:33:02.9715+00:00
-- url     : https://prove2.me/submissions/ea64b7e7-d43a-421e-8bb3-94d2b4b4c3e6

import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB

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
variable {S : Finset (Fin D)} {u : (Fin D → ℂ) → ℝ} {R C₅ : ℝ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution (hub : ∀ x ∈ ball (0 : Fin D → ℂ) R \ coordDiv S, u x ≤ C₅) {z : Fin D → ℂ} {s : ℝ}
    (hs : closedBall z s ⊆ ball 0 R) : BddAbove (u '' (closedBall z s \ coordDiv S)) :=
  ⟨C₅, by rintro _ ⟨x, hx, rfl⟩; exact hub x ⟨hs hx.1, hx.2⟩⟩
end ReciprocityTheory.AnForm.P.RegularChartScaling

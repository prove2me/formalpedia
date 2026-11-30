-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.le_pmo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:41:18.806887+00:00
-- url     : https://prove2.me/submissions/a1cce9c2-e882-47c0-bc53-9e0db60eb112

import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
import Theorems.hex_61.hex_87.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_pmo_bdd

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
    (hs : closedBall z s ⊆ ball 0 R) {x : Fin D → ℂ} (hx : x ∈ closedBall z s \ coordDiv S) :
    u x ≤ pmoff S u z s :=
  le_csSup (pmo_bdd hub hs) (mem_image_of_mem u hx)
end ReciprocityTheory.AnForm.P.RegularChartScaling

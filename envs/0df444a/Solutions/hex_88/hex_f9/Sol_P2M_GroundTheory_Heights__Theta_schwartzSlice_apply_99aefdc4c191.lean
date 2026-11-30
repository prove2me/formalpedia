-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_schwartzSlice_apply_99aefdc4c191
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:43.349697+00:00
-- url     : https://prove2.me/submissions/0347f1b1-963f-497a-8cfb-ebcdeec7e42d

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open MeasureTheory SchwartzMap Real Complex Filter Topology
open scoped FourierTransform ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] {ι : Type} [Fintype ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (F : 𝓢(V₁ × (EuclideanSpace ℝ ι), E)) (x : V₁) (v : (EuclideanSpace ℝ ι)) :
    schwartzSlice F x v = F (x, v) := rfl
end GroundTheory.Heights₂.Theta

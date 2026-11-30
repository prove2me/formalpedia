-- Prove2me | solution 1 for Formalism.MainNotions.chosenWS_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:06:52.994225+00:00
-- url     : https://prove2.me/submissions/e7612c6c-cbb2-4d88-a2f1-264fa7e9de71

import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_59.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions
theorem _root_.solution (hW : ChosenW Fm) (hc : Fm.CoverAll) : ChosenWS Fm := by
  obtain ⟨x0, hx0⟩ := hW
  refine ⟨max x0 (Fm.x1 + 1), fun x hx hxW => ?_⟩
  have hxa : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : Fm.x1 < x := by
    have := le_max_right x0 (Fm.x1 + 1)
    linarith
  obtain ⟨i0, av, bv, hwin, hall⟩ := hx0 x hxa hxW
  have hu : (Fm.D x i0).host.u0.val < (Fm.D x i0).R.n := by
    first
      | exact (Fm.D x i0).host.u0.isLt
      | exact ZMod.val_lt _
  obtain ⟨i1, -, hi1⟩ := hc x hx1 i0 _ av bv hu hwin
  exact ⟨i0, av, bv, hwin, ⟨i1, hi1⟩, hall⟩
end Formalism.MainNotions

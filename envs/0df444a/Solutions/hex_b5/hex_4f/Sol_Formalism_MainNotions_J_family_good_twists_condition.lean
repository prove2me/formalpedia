-- Prove2me | solution 1 for Formalism.MainNotions.J.family_good_twists_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:13:45.558064+00:00
-- url     : https://prove2.me/submissions/6722b157-c354-43bd-a0b1-8c51933afcea

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_e5.hex_95.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVq
import Theorems.hex_61.hex_ed.Thm_Formalism_MainNotions_J_good_twists_condition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : Formalism.MainNotions.TwGood Fm) : Formalism.MainNotions.LocalQuadraticParts.TwistConductorsFamily Fm := by
  obtain ⟨x0, H⟩ := h
  refine ⟨x0, fun x hx0 hx i => ?_⟩
  obtain ⟨-, N0, S, hG⟩ := H x hx0 hx i
  exact good_twists_condition _ _ _ hG
end Formalism.MainNotions.J

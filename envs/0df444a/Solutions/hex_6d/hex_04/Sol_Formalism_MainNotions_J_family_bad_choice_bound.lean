-- Prove2me | solution 1 for Formalism.MainNotions.J.family_bad_choice_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:59:06.863922+00:00
-- url     : https://prove2.me/submissions/11ce0ccf-bee7-4564-aed1-d8b0eb2ae3aa

import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_1c.hex_59.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLf
import Definitions.hex_59.hex_b0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLn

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C0 CH : ℝ) (h : ChosenE Fm C0 CH) : LocalQuadraticParts.FewBadOrbitsFamily Fm := by
  obtain ⟨_, _, Cb, _, _, hb, h⟩ := h
  exact ⟨Cb, hb, h.2.2.1⟩
end Formalism.MainNotions.J

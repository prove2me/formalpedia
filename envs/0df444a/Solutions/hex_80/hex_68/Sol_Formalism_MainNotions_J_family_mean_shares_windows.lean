-- Prove2me | solution 1 for Formalism.MainNotions.J.family_mean_shares_windows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:59:12.661866+00:00
-- url     : https://prove2.me/submissions/a3a28515-019e-4372-b9ac-4fc0f06c1262

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : Formalism.MainNotions.AuxBlock8.ConclusionOnFamily Fm Fm.GK Fm.Gx) : Formalism.MainNotions.LocalQuadraticParts.FontaineFormalPropertiesFamily Fm := by
  obtain ⟨C, δ, _, x0, H⟩ := h
  exact ⟨x0, fun x hx i => (H x hx i).2.1⟩
end Formalism.MainNotions.J

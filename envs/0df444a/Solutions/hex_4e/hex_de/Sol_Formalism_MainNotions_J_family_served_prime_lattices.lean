-- Prove2me | solution 1 for Formalism.MainNotions.J.family_served_prime_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:13:52.143526+00:00
-- url     : https://prove2.me/submissions/ac2111f3-1ba5-4d40-8df2-fbb7280ed909

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Theorems.hex_45.hex_f1.Thm_Formalism_MainNotions_J_served_prime_lattices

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : LinkG Fm) : Formalism.MainNotions.LocalQuadraticParts.G1Family Fm := by
  obtain ⟨C, x0, δ, _, H⟩ := h
  exact ⟨x0, fun x hx i => served_prime_lattices _ _ C _ (H x hx i)⟩
end Formalism.MainNotions.J

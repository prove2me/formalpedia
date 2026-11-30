-- Prove2me | solution 1 for Formalism.L2.Fam.NPC.mxC_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:19:10.800676+00:00
-- url     : https://prove2.me/submissions/aaaeca7a-bdee-4ce9-8d26-ed7f0dfd50ab

import Definitions.hex_51.hex_fe.Def_Formalism_LocalToGlobal_NumberFieldFamilies_GamCSpec
import Definitions.hex_dc.hex_e2.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdTie
import Theorems.hex_a4.hex_a1.Thm_Formalism_L2_Fam_NPC_mxC_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Module Module.End Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)
namespace Formalism.L2.Fam.NPC
theorem _root_.solution (i : LocT B) : (mxC B (jOf B i) (wOf B i) i).IsMaximal := by
  rw [mxC_self]; exact i.2.2.1
end Formalism.L2.Fam.NPC

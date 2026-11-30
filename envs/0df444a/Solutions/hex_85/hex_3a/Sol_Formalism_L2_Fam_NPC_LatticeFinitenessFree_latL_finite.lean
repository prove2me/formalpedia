-- Prove2me | solution 1 for Formalism.L2.Fam.NPC.LatticeFinitenessFree.latL_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:25.243304+00:00
-- url     : https://prove2.me/submissions/9b985aee-a6a2-4e2f-8779-e1276c062acf

import Definitions.hex_c9.hex_c5.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdStd
import Definitions.hex_51.hex_fe.Def_Formalism_LocalToGlobal_NumberFieldFamilies_GamCSpec
import Definitions.hex_9e.hex_1b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
import Theorems.hex_28.hex_a5.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_jMt_injective
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Module
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.LatticeFinitenessFree
open Formalism.L2.Fam.NPC
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)
namespace Formalism.L2.Fam.NPC.LatticeFinitenessFree
theorem _root_.solution (i : LocT B) : (latL B i).Finite := by
  classical
  refine Set.Finite.subset ((what₂.MtLat (what₂.muTw (wOf B i)) (jOf B i)).gen.finite_toSet.preimage
    ((jMt_injective (what₂.muTw (wOf B i)) (jOf B i)).injOn)) fun x hx => hx
end Formalism.L2.Fam.NPC.LatticeFinitenessFree

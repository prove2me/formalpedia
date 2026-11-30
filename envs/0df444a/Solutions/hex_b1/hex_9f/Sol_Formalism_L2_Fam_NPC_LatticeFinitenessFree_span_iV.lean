-- Prove2me | solution 1 for Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_iV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:14.99801+00:00
-- url     : https://prove2.me/submissions/71cb1628-cc9c-446e-a14c-1e8e4bd9af78

import Definitions.hex_8e.hex_d4.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IsLocalizedOfSpan
import Definitions.hex_a8.hex_17.Def_Formalism_LocalToGlobal_NumberFieldFamilies_HeckeStd0Of
import Theorems.hex_d2.hex_4c.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_span_latJ
import Theorems.hex_5f.hex_bc.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_span_image_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Module Polynomial
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.LatticeFinitenessFree
open Formalism.L2.Fam.NPC
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)
variable {B}
namespace Formalism.L2.Fam.NPC.LatticeFinitenessFree
theorem _root_.solution (j : ℕ) (w : what₂.places.Pl) :
    Submodule.span (FractionRing (B.Oc j w)) (B.iV j w '' latJ j w) = ⊤ :=
  span_image_top (B.ec j w) (B.iV j w) (Module.Free.chooseBasis what₂.LL _) (B.iV_basis j w _).2 _ (span_latJ j w)
end Formalism.L2.Fam.NPC.LatticeFinitenessFree

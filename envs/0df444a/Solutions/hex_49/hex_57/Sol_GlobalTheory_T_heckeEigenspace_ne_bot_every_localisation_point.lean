-- Prove2me | solution 1 for GlobalTheory.T.heckeEigenspace_ne_bot_every_localisation_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:48:40.985101+00:00
-- url     : https://prove2.me/submissions/482c3881-a286-492e-a8a0-96ec0c486048

import Mathlib
import Definitions.hex_28.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeEigenspaceNeBotEveryLocalisationPoint
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_cb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeEigenspaceNeBotEveryLocalisationPointStatement
import Theorems.hex_38.hex_b6.Thm_Formalism_L2_Fam_NPC_partCompl_of
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_9e.hex_5a.Thm_GlobalTheory_EigOcc_heckeEig_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂) (hs : HeckeStd0 B) (hd : FinDimV B) (hL : MtLoc B (partCompl_of hs hd)) (hAct : ActEx B (partCompl_of hs hd)), ActHK B hs hd hL hAct → ∀ (i : LocT B) (x : XOf B i), heckeEig (TOf B i) (actC B (partCompl_of hs hd) hAct i) x ≠ ⊥ := by
  first | exact @GlobalTheory.EigOcc.heckeEig_ne_bot | exact GlobalTheory.EigOcc.heckeEig_ne_bot | (intros; apply GlobalTheory.EigOcc.heckeEig_ne_bot <;> assumption)
end _root_.GlobalTheory.T

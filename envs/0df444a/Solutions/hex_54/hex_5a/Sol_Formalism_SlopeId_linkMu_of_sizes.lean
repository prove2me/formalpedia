-- Prove2me | solution 1 for Formalism.SlopeId.linkMu_of_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:33:07.76597+00:00
-- url     : https://prove2.me/submissions/0ddf7192-4108-4036-a394-0d07ba55b9e7

import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_c6.hex_50.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeWire
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Definitions.hex_29.hex_c4.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_LinkedMeasures_SlopeId
import Theorems.hex_e6.hex_5e.Thm_Formalism_SlopeId_muZero_free
import Theorems.hex_88.hex_9a.Thm_Formalism_SlopeId_muTu_of_size
import Theorems.hex_7a.hex_af.Thm_Formalism_SlopeId_muDGam_of_size
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_b4.hex_e8.Thm_Formalism_MainNotions_J_linkMu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.SlopeId
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory
namespace Formalism.SlopeId
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hT : Formalism.MainNotions.TuSize Fm) (hG : Formalism.MainNotions.DGamSize Fm) (hF : J.MuFG Fm)
    (hR : J.MuRank Fm) : LinkMu Fm :=
  J.linkMu Fm (muZero_free Fm) hF hR (muTu_of_size Fm hT) (muDGam_of_size Fm hG)
end Formalism.SlopeId

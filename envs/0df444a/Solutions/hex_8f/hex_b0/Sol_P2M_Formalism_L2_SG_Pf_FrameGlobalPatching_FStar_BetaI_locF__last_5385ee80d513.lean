-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_locF__last_5385ee80d513
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:04.907424+00:00
-- url     : https://prove2.me/submissions/71e1e4a9-8093-473b-b3b2-a2fb4562f143

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_a9.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdN
import Definitions.hex_f7.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIA
import Theorems.hex_ce.hex_04.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_locF__eq_e3f835c0bb49
import Theorems.hex_42.hex_b3.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_frame_lastG
import Theorems.hex_ac.hex_99.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_sF__last_51bffadc03f0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open BwdNP
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
variable (p : PlF D) {T' : D.host.E} (G : LFlag (VS D) D.R.rS T')
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI
theorem _root_.solution : locF' Zd p G (Fin.last D.R.rS) = baseChange₂ D p G.fl.z := by
  rw [locF'_eq, sF'_last, one_smul, frame_lastG]
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI

-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.SplitPf.omega_finite_volume_of_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:58:07.028145+00:00
-- url     : https://prove2.me/submissions/1ebd25e1-cd74-47b8-93f1-ded409e14494

import Mathlib
import Definitions.hex_35.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSBoxVolPf
import Definitions.hex_72.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSOmDecomp
import Definitions.hex_98.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSAdTup
import Definitions.hex_b7.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSKfOrb
import Definitions.hex_ae.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSLocSB
import Definitions.hex_9f.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSWittLoc
import Definitions.hex_02.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitPf
import Theorems.hex_40.hex_15.Thm_Formalism_L2_SG_Pf_NcS_BoxVolPf_box_volume_holds
import Theorems.hex_6d.hex_fa.Thm_Formalism_L2_SG_Pf_NcS_FinVolSk_omFinVol_of
import Theorems.hex_7d.hex_32.Thm_Formalism_L2_SG_Pf_NcS_KfOrbPf_finite_orbit_holds
import Theorems.hex_83.hex_5a.Thm_Formalism_L2_SG_Pf_NcS_LocSBPf_locSB_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.SplitPf
open Formalism.L2.SG.Pf.NcS
namespace Formalism.L2.SG.Pf.NcS.SplitPf
theorem _root_.solution (hW : LocSBPf.WittLocT) (hI : LocSBPf.IntWittAE) : SplitSk.OmFinVol := by

  have hLoc : FinVolSk.LocSB := LocSBPf.locSB_of hW hI
  exact FinVolSk.omFinVol_of KfOrbPf.finite_orbit_holds hLoc BoxVolPf.box_volume_holds
end Formalism.L2.SG.Pf.NcS.SplitPf

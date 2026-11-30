-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.SplitPf.omega_splitting_of_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:00:33.82621+00:00
-- url     : https://prove2.me/submissions/92712229-2b61-4127-b8e2-87869077f66d

import Mathlib
import Definitions.hex_35.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSBoxVolPf
import Definitions.hex_72.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSOmDecomp
import Definitions.hex_98.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSAdTup
import Definitions.hex_b7.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSKfOrb
import Definitions.hex_ae.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSLocSB
import Definitions.hex_9f.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSWittLoc
import Definitions.hex_02.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitPf
import Theorems.hex_7c.hex_bf.Thm_Formalism_L2_SG_Pf_NcS_SplitPf_omega_finite_volume_of_witt
import Theorems.hex_fa.hex_d3.Thm_Formalism_L2_SG_Pf_NcS_AdTupPf_admissible_tuple_holds
import Theorems.hex_3c.hex_95.Thm_Formalism_L2_SG_Pf_NcS_OmDecompPf_omega_decomposition_holds
import Theorems.hex_8f.hex_f6.Thm_Formalism_L2_SG_Pf_NcS_SplitSk_splitOm_of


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
theorem _root_.solution (hW : LocSBPf.WittLocT) (hI : LocSBPf.IntWittAE) : Formalism.L2.SG.Pf.NcSplitS.SplitOm := by

  apply SplitSk.splitOm_of AdTupPf.admissible_tuple_holds OmDecompPf.omega_decomposition_holds
  exact omega_finite_volume_of_witt hW hI
end Formalism.L2.SG.Pf.NcS.SplitPf

-- Prove2me | solution 1 for Formalism.MainNotions.Ext.addPtW_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:04:00.759738+00:00
-- url     : https://prove2.me/submissions/57d332ba-3183-4992-b42c-6a2d34b54e93

import Definitions.hex_ec.hex_96.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfZero
import Definitions.hex_90.hex_b9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglPtW
import Definitions.hex_f4.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtPhDualWHolds
import Theorems.hex_b6.hex_ac.Thm_formal_group_add_generation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution : AddPtW :=
  fun p _ g hOk hF σ a b ha hb =>
    formal_group_add_generation ℂ_[p] (Formalism.MainNotions.GL3Theta.Wp p) g.l g.ex hOk.2.2.1 hOk.2.2.2 hF σ a b ha hb
end Formalism.MainNotions.Ext

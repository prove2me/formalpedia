-- Prove2me | solution 1 for Formalism.MainNotions.Ext.linPtW_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:06:00.14763+00:00
-- url     : https://prove2.me/submissions/a61c1b2f-513d-481f-862b-0fc0cbade086

import Definitions.hex_ec.hex_96.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfZero
import Definitions.hex_90.hex_b9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglPtW
import Definitions.hex_f4.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtPhDualWHolds
import Theorems.hex_4b.hex_55.Thm_formal_group_lin_generation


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
theorem _root_.solution : LinPtW :=
  fun p _ g hOk hF ι _ c hc σ a ha =>
    formal_group_lin_generation ℂ_[p] (Formalism.MainNotions.GL3Theta.Wp p) g.l g.ex hOk.2.2.1 hOk.2.2.2 hF ι c hc σ a ha
end Formalism.MainNotions.Ext

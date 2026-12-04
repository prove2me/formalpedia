-- Prove2me | solution 1 for Formalism.MainNotions.Ext.stmt_endIntW_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:32:20.086918+00:00
-- url     : https://prove2.me/submissions/9dc51bcf-2cf3-4cc9-a7f3-c2edda39b462

import Definitions.hex_58.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpInertOf
import Definitions.hex_88.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWOfOkp
import Definitions.hex_73.hex_34.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OkpInert
import Definitions.hex_5c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_InertPrime
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Theorems.hex_ff.hex_4a.Thm_Formalism_MainNotions_Ext_okpInert_holds
import Theorems.hex_7e.hex_23.Thm_Formalism_MainNotions_Ext_stmt_endIntW_of_okp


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.GL3Theta.StatementEndomorphismIntegralWitt D := stmt_endIntW_of_okp D (okpInert_holds D)
end Formalism.MainNotions.Ext

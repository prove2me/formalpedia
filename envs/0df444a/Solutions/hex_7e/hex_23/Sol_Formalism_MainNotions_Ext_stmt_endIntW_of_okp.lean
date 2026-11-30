-- Prove2me | solution 1 for Formalism.MainNotions.Ext.stmt_endIntW_of_okp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:11:04.984448+00:00
-- url     : https://prove2.me/submissions/21f70727-840d-4a30-9dc6-4ceea729786e

import Definitions.hex_17.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EndIntWOf
import Definitions.hex_70.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WfSubst
import Definitions.hex_9a.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WfRing
import Mathlib
import Definitions.hex_ea.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EvenPowerSeries_WqEven
import Definitions.hex_85.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittLogarithm
import Definitions.hex_62.hex_bd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittFrobeniusEnd
import Definitions.hex_88.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWOfOkp
import Theorems.hex_76.hex_64.Thm_Formalism_MainNotions_Ext_endIntWG_holds
import Theorems.hex_6f.hex_66.Thm_Formalism_MainNotions_Ext_endIntW_of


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hO : Formalism.MainNotions.GL3Theta.okpInert D) : Formalism.MainNotions.GL3Theta.StatementEndomorphismIntegralWitt D :=
  endIntW_of endIntWG_holds D hO
end Formalism.MainNotions.Ext

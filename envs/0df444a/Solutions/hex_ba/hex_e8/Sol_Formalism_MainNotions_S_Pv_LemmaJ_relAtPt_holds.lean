-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.LemmaJ.relAtPt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:23:44.028367+00:00
-- url     : https://prove2.me/submissions/b6fbdc69-57e4-4390-aacb-0abcc1ec7556

import Definitions.hex_23.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRelAtPt
import Definitions.hex_e7.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRootJac
import Definitions.hex_86.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRootHaar
import Definitions.hex_d0.hex_2d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpOrbQuot
import Definitions.hex_62.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_84.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalAmpRoot
import Theorems.hex_4c.hex_4d.Thm_amplifier_relation_at_point


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.LemmaJ
namespace Formalism.MainNotions.S.Pv.LemmaJ
theorem _root_.solution : RelAtPt := (show PI.AmpRoot.RelAtPt ↔ RelAtPt from Iff.rfl).mp _root_.amplifier_relation_at_point
end Formalism.MainNotions.S.Pv.LemmaJ

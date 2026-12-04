-- Prove2me | solution 1 for P2M_Formalism_MainNotions_S_Pv_LemmaJ_exists_orbQuot__9166c5fefa2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:38:42.598601+00:00
-- url     : https://prove2.me/submissions/72a19a49-3f51-4596-90e1-702e29ec841b

import Definitions.hex_23.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRelAtPt
import Definitions.hex_e7.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRootJac
import Definitions.hex_86.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRootHaar
import Definitions.hex_d0.hex_2d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpOrbQuot
import Definitions.hex_62.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_84.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalAmpRoot
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN
import Theorems.hex_69.hex_fe.Thm_orbQuotEx_of_haarLieN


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
theorem _root_.solution : OrbQuotEx := (show PI.AmpOrbQ.OrbQuotEx ↔ OrbQuotEx from Iff.rfl).mp (_root_.orbQuotEx_of_haarLieN (show PI.AmpOrbQ.HaarLieN from Formalism.MainNotions.BridgeCSB.haarLieN))
end Formalism.MainNotions.S.Pv.LemmaJ

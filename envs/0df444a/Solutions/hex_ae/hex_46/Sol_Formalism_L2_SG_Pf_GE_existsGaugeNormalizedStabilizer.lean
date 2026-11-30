-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GE.existsGaugeNormalizedStabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:38:42.205611+00:00
-- url     : https://prove2.me/submissions/e5d551dd-50f4-402a-97dd-7e6062ec47af

import Definitions.hex_a0.hex_dc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ExistsGaugeNormalizedStabilizer
import Definitions.hex_b9.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGEB
import Definitions.hex_4b.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ExistsGaugeNormalizedStabilizer
import Theorems.hex_b5.hex_dc.Thm_exists_gaugeNormalizedStabilizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GE
namespace Formalism.L2.SG.Pf.GE
theorem _root_.solution : ExistsGaugeMeasureForEachRank := (show PI.ExistsGaugeMeasureForEachRank.ExistsGaugeMeasureForEachRank ↔ ExistsGaugeMeasureForEachRank from Iff.rfl).mp _root_.exists_gaugeNormalizedStabilizer
end Formalism.L2.SG.Pf.GE

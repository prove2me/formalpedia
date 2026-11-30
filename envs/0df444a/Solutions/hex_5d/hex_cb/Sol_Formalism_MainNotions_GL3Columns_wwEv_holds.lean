-- Prove2me | solution 1 for Formalism.MainNotions.GL3Columns.wwEv_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:44:19.823132+00:00
-- url     : https://prove2.me/submissions/09508e9f-6a65-4b51-a3e4-0dd527400308

import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_da.hex_a4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IsoDualPair
import Definitions.hex_e3.hex_88.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IsoFunV
import Definitions.hex_4f.hex_91.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IsoScaleA
import Definitions.hex_b7.hex_47.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IsoInvMetric
import Definitions.hex_e1.hex_86.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalDeg
import Definitions.hex_ea.hex_db.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IsoDerivB
import Definitions.hex_01.hex_79.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwCauchyBinet
import Definitions.hex_9f.hex_1a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwMinorExpand
import Definitions.hex_72.hex_c6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwMain
import Definitions.hex_e1.hex_fa.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwEval
import Definitions.hex_c4.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwInjective
import Definitions.hex_02.hex_4c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ThetaIsometryFactsHold
import Theorems.hex_b1.hex_bf.Thm_minor_evaluation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Columns
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.GL3Columns
theorem _root_.solution (D : D7) : wwEv D := fun l _ N0 N1 nu Th x I => minor_evaluation (Bool × HH D) l N0 N1 nu Th x I
end Formalism.MainNotions.GL3Columns

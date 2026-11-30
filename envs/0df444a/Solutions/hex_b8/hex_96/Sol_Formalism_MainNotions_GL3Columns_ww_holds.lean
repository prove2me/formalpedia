-- Prove2me | solution 1 for Formalism.MainNotions.GL3Columns.ww_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:40:27.532576+00:00
-- url     : https://prove2.me/submissions/5f6f6aab-9218-43a7-9a35-b73bdf870f38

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
import Theorems.hex_73.hex_af.Thm_minor_identity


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
theorem _root_.solution (D : D7) : ww D :=
  fun l _ N0 N1 nu Th ph Q hQ y' => minor_identity (Bool × HH D) l N0 N1 nu Th ph Q hQ y'
end Formalism.MainNotions.GL3Columns

-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.jetsHigh_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:51:34.697135+00:00
-- url     : https://prove2.me/submissions/87e5f258-2d5d-4f69-88be-ea55ba13fad9

import Definitions.hex_c9.hex_75.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CubeOfTwoIdentities
import Definitions.hex_b3.hex_8c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LevelRestrictionOfGroupLawAlt
import Definitions.hex_2a.hex_44.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CubeRelationOfParallelogram
import Definitions.hex_48.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhGram
import Definitions.hex_f9.hex_2b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GramUnit
import Definitions.hex_9f.hex_5f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GramIso
import Definitions.hex_67.hex_d5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhDualGram
import Definitions.hex_1b.hex_4e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglPhSplit
import Definitions.hex_65.hex_c5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_JetsPhW
import Definitions.hex_28.hex_d8.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LevelRestrictionOfGroupLawHolds
import Theorems.hex_7a.hex_fa.Thm_jets_high


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3r7
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution : JetsHigh :=
  fun p _ g hOk => jets_high p g.W g.wq g.ex g.ph hOk.1.1 hOk.1.2.1 hOk.1.2.2.1 hOk.1.2.2.2.1 hOk.1.2.2.2.2.1 hOk.2.1 hOk.2.2.1
    hOk.2.2.2
end Formalism.MainNotions.Ext.CutA

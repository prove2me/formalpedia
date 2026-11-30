-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.phGramG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:39:34.340544+00:00
-- url     : https://prove2.me/submissions/c5ee0aab-3398-45b6-abe0-cf98c87720a4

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
import Theorems.hex_64.hex_c2.Thm_Formalism_MainNotions_Ext_CutA_fglData
import Theorems.hex_31.hex_2f.Thm_P2M_phase_gram__752b346373ac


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
theorem _root_.solution : PhGramG := by
  first
  | exact phase_gram'
  | (intro p _ g; intros; apply phase_gram' <;> first | exact fglData g ‹_› | assumption)
  | (unfold PhGramG; done)
end Formalism.MainNotions.Ext.CutA

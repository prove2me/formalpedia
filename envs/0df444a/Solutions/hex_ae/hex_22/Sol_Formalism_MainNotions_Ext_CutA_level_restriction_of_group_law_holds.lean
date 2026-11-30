-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.level_restriction_of_group_law_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:55:10.166261+00:00
-- url     : https://prove2.me/submissions/ac7f2903-ea2e-46e3-ab8b-5f219d7ee936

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
import Theorems.hex_25.hex_b3.Thm_Formalism_MainNotions_Ext_CutA_ph0
import Theorems.hex_08.hex_df.Thm_PI_Final_FglPhSplit_norm_units_of_calculation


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
theorem _root_.solution : LevelRestrictionOfGroupLaw := by
  intro p _ g S hg H1 H2 κ ι ι' _ _ _ b b' b'' hb hb' hb'' hd h1 h2
  exact PI.Final.FglPhSplit.norm_units_of_calculation ℂ_[p] (Wp p) ⟨g.l, g.ex, g.ph⟩ S hg.2.2.1 hg.2.2.2 (ph0 g) H1 H2 κ ι ι' b b' b'' hb hb' hb''
    hd h1 h2
end Formalism.MainNotions.Ext.CutA

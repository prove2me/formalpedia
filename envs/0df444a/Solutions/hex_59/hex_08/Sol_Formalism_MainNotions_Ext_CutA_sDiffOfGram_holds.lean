-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.sDiffOfGram_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:00:12.097526+00:00
-- url     : https://prove2.me/submissions/9b318df0-2962-4451-ae4d-e08070d4d410

import Definitions.hex_28.hex_d8.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LevelRestrictionOfGroupLawHolds
import Definitions.hex_16.hex_b8.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNorm
import Definitions.hex_fb.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SDiffGram
import Definitions.hex_a6.hex_26.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BeConjNorm
import Definitions.hex_e8.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNormHolds
import Theorems.hex_e8.hex_ab.Thm_Formalism_MainNotions_Ext_CutA_l0
import Theorems.hex_25.hex_b3.Thm_Formalism_MainNotions_Ext_CutA_ph0
import Theorems.hex_82.hex_43.Thm_PI_Final_SDiffGram_s_difference_gram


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
theorem _root_.solution : SDiffOfGram := by
  intro p _ g S hOk h0 hsw hadd hmul hG hC κ ι ι' _ _ _ a a' ha ha'
  exact PI.Final.SDiffGram.s_difference_gram p g.l g.ex g.ph (l0 g) hOk.2.2.1 hOk.2.2.2 (ph0 g) S h0 hsw hadd hmul hG hC κ ι ι' a a' ha ha'
end Formalism.MainNotions.Ext.CutA

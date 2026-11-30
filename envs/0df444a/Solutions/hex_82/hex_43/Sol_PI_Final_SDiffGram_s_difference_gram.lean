-- Prove2me | solution 1 for PI.Final.SDiffGram.s_difference_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:22:12.902056+00:00
-- url     : https://prove2.me/submissions/b18b2263-10d6-434c-a9a7-6da40c8e912e

import Mathlib
import Definitions.hex_dd.hex_82.Def_Formalism_PeriodIntegrals_SDiffGram
import Definitions.hex_ea.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramDifferenceRenaming_SDiffGramMain
import Definitions.hex_fb.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SDiffGram
import Theorems.hex_2d.hex_4e.Thm_PI_UnitaryGroupMassFormula_SDiffGram_sDiffGram_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.Final PI.Final.SDiffGram
namespace PI.Final.SDiffGram
theorem _root_.solution : PI.SDiffGram.SDiffGram := PI.UnitaryGroupMassFormula.SDiffGram.sDiffGram_main
end PI.Final.SDiffGram

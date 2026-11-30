-- Prove2me | solution 1 for explicitFormula_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:13.4722+00:00
-- url     : https://prove2.me/submissions/1a902f26-6edc-4858-ab5b-9e3c7f03e9d1

import Mathlib
import Definitions.hex_02.hex_47.Def_Formalism_PeriodIntegrals_ExplicitFormula
import Definitions.hex_98.hex_e6.Def_Formalism_PeriodIntegrals_ZerosWindow
import Definitions.hex_66.hex_c9.Def_Formalism_PeriodIntegrals_ZerosWindowIn
import Definitions.hex_3e.hex_8b.Def_Formalism_PeriodIntegrals_DiscIn
import Definitions.hex_29.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LocalLemmaOfHelpers
import Definitions.hex_92.hex_59.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ExplicitFormula
import Theorems.hex_67.hex_fe.Thm_PI_EF_explicitFormula_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.ZerosWindow → PI.DiscFactor → PI.DiscLog → PI.LBoundRight →
    PI.ZetaBoundRight → PI.LInvRight → PI.ExplicitFormula :=
  PI.EF.explicitFormula_main

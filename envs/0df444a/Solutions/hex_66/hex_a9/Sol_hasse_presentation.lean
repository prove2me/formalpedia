-- Prove2me | solution 1 for hasse_presentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:03:31.841195+00:00
-- url     : https://prove2.me/submissions/bc94ca31-d69e-4749-b2f1-da95b3719704

import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_55.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseDerivativeFiltration_HasseMemHfr
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Theorems.hex_42.hex_9a.Thm_PI_UnitaryGroupMassFormula_HassePresH_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.HassePresH := PI.UnitaryGroupMassFormula.HassePresH.main

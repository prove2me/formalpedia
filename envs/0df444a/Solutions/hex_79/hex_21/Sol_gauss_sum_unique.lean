-- Prove2me | solution 1 for gauss_sum_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:12.622327+00:00
-- url     : https://prove2.me/submissions/795e222a-f167-41fb-8f0d-a8549409bcda

import Definitions.hex_c4.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_GaussUniqMain
import Definitions.hex_d8.hex_19.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SwGaussUniq
import Theorems.hex_93.hex_e3.Thm_PI_SwBig_GU_gaussUniq_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SwBig.GaussUniq := PI.SwBig.GU.gaussUniq_main

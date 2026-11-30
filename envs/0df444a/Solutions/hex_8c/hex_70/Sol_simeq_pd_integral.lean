-- Prove2me | solution 1 for simeq_pd_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T16:13:24.375849+00:00
-- url     : https://prove2.me/submissions/0aebd480-c148-4944-9356-427af873ca52

import Mathlib
import Definitions.hex_0d.hex_22.Def_Formalism_PeriodIntegrals_SimeqPdInt
import Definitions.hex_30.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialCoefficientSeries_CoeffExpMvEqTs
import Definitions.hex_b7.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SimeqPdInt
import Theorems.hex_ad.hex_03.Thm_PI_UnitaryGroupMassFormula_SimeqPdInt_target


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SimeqPdInt.Target := PI.UnitaryGroupMassFormula.SimeqPdInt.target

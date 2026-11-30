-- Prove2me | solution 1 for GZeroLogBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:34:15.362065+00:00
-- url     : https://prove2.me/submissions/c45f8032-36b3-461c-8279-7314618afa8d

import Mathlib
import Definitions.hex_ef.hex_c8.Def_Formalism_PeriodIntegrals_GZeroLogBound
import Definitions.hex_4e.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GeneralLinearCardBound_ZeroLogBound
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Theorems.hex_d1.hex_b6.Thm_PI_GZeroLogBound_UnitaryGroupMassFormula_target


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.GZeroLogBound.Target := PI.GZeroLogBound.UnitaryGroupMassFormula.target

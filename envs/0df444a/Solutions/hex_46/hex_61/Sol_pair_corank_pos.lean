-- Prove2me | solution 1 for pair_corank_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:21:59.691701+00:00
-- url     : https://prove2.me/submissions/54d5b173-0772-4663-aef2-145abc0c0368

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Definitions.hex_1c.hex_b6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PairCorankPos
import Theorems.hex_75.hex_0d.Thm_PI_PairCorankPos_W_corankPosG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.PairCorankPos.CorankPosG := PI.PairCorankPos.W.corankPosG

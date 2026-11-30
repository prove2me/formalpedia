-- Prove2me | solution 1 for square_pair_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:31:25.240485+00:00
-- url     : https://prove2.me/submissions/c34ad132-c0fa-445b-aaff-717942251b96

import Mathlib
import Definitions.hex_22.hex_76.Def_Formalism_PeriodIntegrals_SqPair
import Definitions.hex_65.hex_58.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocCartanPair
import Definitions.hex_be.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_SqPairLocalOf
import Definitions.hex_2f.hex_95.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqPairLocal
import Theorems.hex_ea.hex_ad.Thm_PI_SqPairLocal_sqPairLocal_of
import Theorems.hex_09.hex_9a.Thm_local_cartan_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SqPair.PLocalAll := PI.SqPairLocal.sqPairLocal_of local_cartan_pair

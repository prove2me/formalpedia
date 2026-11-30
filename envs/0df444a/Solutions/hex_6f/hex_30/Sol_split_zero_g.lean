-- Prove2me | solution 1 for split_zero_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:08.109263+00:00
-- url     : https://prove2.me/submissions/e47cc29b-f738-4238-b259-99ef9660dd23

import Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
import Definitions.hex_dd.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_IsClosedSimeqZero
import Definitions.hex_16.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitZeroG
import Theorems.hex_26.hex_f8.Thm_PI_SZGW_splitZeroG_of
import Theorems.hex_3c.hex_b9.Thm_PI_SZGW_zcFacts_holds
import Theorems.hex_1f.hex_78.Thm_PI_SZGW_zpInt_holds
import Theorems.hex_42.hex_3e.Thm_PI_SZGW_zpSimeq_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SplitZeroG.SplitZeroG :=
  PI.SZGW.splitZeroG_of PI.SZGW.zpSimeq_holds PI.SZGW.zpInt_holds PI.SZGW.zcFacts_holds

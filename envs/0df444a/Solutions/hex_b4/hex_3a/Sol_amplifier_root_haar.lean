-- Prove2me | solution 1 for amplifier_root_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:48.498674+00:00
-- url     : https://prove2.me/submissions/7b6d2dbc-81fc-441e-9766-0eec8c36c2e5

import Definitions.hex_2c.hex_72.Def_Formalism_PeriodIntegrals_AmpRootH
import Definitions.hex_f2.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_RootHaarMain
import Definitions.hex_86.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRootHaar
import Theorems.hex_ad.hex_c9.Thm_PI_AmpRootHaarW_rootHaar_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.AmpRootH.RootHaar := PI.AmpRootHaarW.rootHaar_main

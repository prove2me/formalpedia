-- Prove2me | solution 1 for weylForK_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:01:08.79096+00:00
-- url     : https://prove2.me/submissions/1717018d-4587-4bbf-9aa4-8d507402eccc

import Definitions.hex_76.hex_7b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeylForK
import Definitions.hex_8a.hex_86.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForU
import Definitions.hex_63.hex_57.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForK
import Theorems.hex_2b.hex_e8.Thm_weylForK_of
import Theorems.hex_10.hex_d0.Thm_weylForU_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.WeylForK := weylForK_of weylForU_closed

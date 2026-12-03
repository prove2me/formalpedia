-- Prove2me | solution 1 for nablaDim_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:14.072172+00:00
-- url     : https://prove2.me/submissions/bf69b5fd-c672-4ebb-b0a3-fffc448ea3c4

import Definitions.hex_2e.hex_74.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeylForU
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ModelIso
import Definitions.hex_00.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PolyCoef
import Definitions.hex_ad.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryDense
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Definitions.hex_8a.hex_86.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForU
import Theorems.hex_5d.hex_28.Thm_Formalism_L2_G_Model_weyl_dualWeyl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.NablaDim := fun n nu h => Formalism.L2.G.Model.weyl_dualWeyl ℂ n nu h

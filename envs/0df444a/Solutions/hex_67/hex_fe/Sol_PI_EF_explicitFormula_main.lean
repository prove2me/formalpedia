-- Prove2me | solution 1 for PI.EF.explicitFormula_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:38:35.885447+00:00
-- url     : https://prove2.me/submissions/2eab1eca-7a41-4270-b77f-e27d7f04ead0

import Mathlib
import Definitions.hex_3e.hex_8b.Def_Formalism_PeriodIntegrals_DiscIn
import Definitions.hex_66.hex_c9.Def_Formalism_PeriodIntegrals_ZerosWindowIn
import Definitions.hex_0f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_Assemble
import Definitions.hex_28.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_PerronGlue
import Definitions.hex_f3.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LocalProofs
import Definitions.hex_49.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LogWindowLe
import Definitions.hex_d3.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LGrowthFinal
import Definitions.hex_29.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LocalLemmaOfHelpers
import Theorems.hex_dc.hex_33.Thm_PI_EF_localLemma_of_helpers
import Theorems.hex_ed.hex_6d.Thm_PI_EF_explicitFormula_of_local
import Theorems.hex_ad.hex_7d.Thm_PI_EF_perron_gluing_sides


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.EF
namespace PI.EF
theorem _root_.solution (hZW : PI.ZerosWindow) (hDF : PI.DiscFactor) (hDL : PI.DiscLog)
    (hLB : PI.LBoundRight) (hZB : PI.ZetaBoundRight) (hLI : PI.LInvRight) : PI.ExplicitFormula :=
  explicitFormula_of_local hZW (localLemma_of_helpers hZW hDF hDL hLB hZB hLI) perron_gluing_sides
end PI.EF

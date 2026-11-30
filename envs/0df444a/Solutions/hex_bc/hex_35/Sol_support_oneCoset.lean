-- Prove2me | solution 1 for support_oneCoset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:09.363462+00:00
-- url     : https://prove2.me/submissions/7eff5e78-4191-4d5e-87da-d44167b9c5a6

import Definitions.hex_a8.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_OneCosetSharpOfPatClosed
import Definitions.hex_a9.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_KappaZeroAlt
import Definitions.hex_72.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_AllowColLt
import Definitions.hex_91.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_EntryEmbedMatrix
import Definitions.hex_85.hex_56.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OneCosetSharp
import Theorems.hex_4d.hex_3c.Thm_PI_OneCosetSharp_W_C2_claim2
import Theorems.hex_d1.hex_85.Thm_PI_OneCosetSharp_W_gaStep
import Theorems.hex_c8.hex_28.Thm_PI_OneCosetSharp_W_kappaZero
import Theorems.hex_60.hex_12.Thm_PI_OneCosetSharp_W_nElem
import Theorems.hex_61.hex_3f.Thm_PI_OneCosetSharp_W_oneCosetSharp_of_patClosed
import Theorems.hex_d9.hex_7b.Thm_PI_OneCosetSharp_W_patClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.OneCosetSharp.OneCosetSharp :=
  PI.OneCosetSharp.W.oneCosetSharp_of_patClosed PI.OneCosetSharp.W.patClosed PI.OneCosetSharp.W.kappaZero
    PI.OneCosetSharp.W.nElem PI.OneCosetSharp.W.gaStep PI.OneCosetSharp.W.C2.claim2

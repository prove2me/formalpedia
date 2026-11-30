-- Prove2me | solution 1 for projectiveOverOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:36.4156+00:00
-- url     : https://prove2.me/submissions/e3bed540-7ae2-494c-b266-e43a6d961c76

import Mathlib
import Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Definitions.hex_1a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_ProjOfFreeIdem
import Definitions.hex_44.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_IsFieldOfNonsq
import Definitions.hex_69.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocOProj
import Theorems.hex_ff.hex_ae.Thm_PI_LocHerm_OProj_locOProj_of
import Theorems.hex_94.hex_43.Thm_PI_LocHerm_OProj_nonSqCase
import Theorems.hex_19.hex_4c.Thm_PI_LocHerm_OProj_sqCase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LocHerm.LocOProj :=
  PI.LocHerm.OProj.locOProj_of PI.LocHerm.OProj.sqCase PI.LocHerm.OProj.nonSqCase

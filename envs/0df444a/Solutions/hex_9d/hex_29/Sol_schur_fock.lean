-- Prove2me | solution 1 for schur_fock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:25.619464+00:00
-- url     : https://prove2.me/submissions/1669cbae-fe67-4c71-a9b7-98b10f4ff352

import Definitions.hex_b4.hex_d2.Def_Formalism_PeriodIntegrals_SchurFock
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_4a.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurOrthogonality_SchurFockOf
import Definitions.hex_72.hex_db.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurFock
import Theorems.hex_cb.hex_53.Thm_PI_WSF_schurFock_of
import Theorems.hex_81.hex_c3.Thm_highest_weight_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SchurFock := PI.WSF.schurFock_of highest_weight_irreducible

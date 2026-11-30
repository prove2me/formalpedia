-- Prove2me | solution 1 for automorphism_lattice_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:12:59.49678+00:00
-- url     : https://prove2.me/submissions/e59b3f8a-ab81-4976-bd99-e52933784f43

import Mathlib
import Definitions.hex_46.hex_94.Def_Formalism_PeriodIntegrals_AutLzFinite
import Definitions.hex_30.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismFiniteness_AutLzFinMain
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Theorems.hex_8f.hex_55.Thm_PI_AutLzFinite_SlopeTestRemainingChoices_autLzFin_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem _root_.solution (D : Formalism.BasicNotions.D7) : PI.AutLzFinite.AutLzFin D :=
  PI.AutLzFinite.SlopeTestRemainingChoices.autLzFin_main D

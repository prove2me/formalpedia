-- Prove2me | solution 1 for fock_joint_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:23:10.207803+00:00
-- url     : https://prove2.me/submissions/152da2e6-17a0-40b9-992d-8749ce26fb3b

import Definitions.hex_26.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_FockJointMultOfCauchy
import Definitions.hex_c9.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_CauchyFin
import Definitions.hex_e9.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FockJointMult
import Theorems.hex_d6.hex_c3.Thm_PI_FJM_cauchy_highest_weight
import Theorems.hex_f5.hex_12.Thm_PI_FJM_fockJointMult_of_cauchy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.FockDegreeTwoParts.JointMult := PI.FJM.fockJointMult_of_cauchy PI.FJM.cauchy_highest_weight

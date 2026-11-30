-- Prove2me | solution 1 for PI.BICNZ.betaInfCoefNZ_of_limits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:00:30.123794+00:00
-- url     : https://prove2.me/submissions/7d94a0f4-8fa1-4b39-b839-291cfc6bd985

import Definitions.hex_48.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Factor
import Definitions.hex_70.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_InnerInvOfDS
import Definitions.hex_0c.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Smooth
import Definitions.hex_45.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Assemble
import Theorems.hex_64.hex_c7.Thm_PI_BICNZ_betaFactor_of
import Theorems.hex_8c.hex_f1.Thm_PI_BICNZ_betaInfCoefNZ_of
import Theorems.hex_1d.hex_93.Thm_PI_BICNZ_left_profile_contDiff_two
import Theorems.hex_ec.hex_9e.Thm_PI_BICNZ_phiAt_of
import Theorems.hex_c3.hex_98.Thm_PI_BICNZ_right_profile_contDiff_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.BICNZ
namespace PI.BICNZ
theorem _root_.solution (hS : Formalism.FourierDecayAlt.ThreeDimData.SchurH) (hL : LeftLimit) (hR : RightLimit) :
    Formalism.MainNotions.S.Pv.BetaCut.BetaInfCoefNZ :=
  betaInfCoefNZ_of (betaFactor_of (phiAt_of hS) left_profile_contDiff_two right_profile_contDiff_two) hL hR
end PI.BICNZ

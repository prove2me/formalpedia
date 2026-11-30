-- Prove2me | solution 1 for PI.BICNZ.betaInfCoefNZ_proof_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:10:14.440244+00:00
-- url     : https://prove2.me/submissions/63c13bf6-eeca-4b8f-9d6e-67c9423334bd

import Definitions.hex_45.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Assemble
import Definitions.hex_82.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_LimRightLimit
import Definitions.hex_bd.hex_a7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BetaInfCoefNZ
import Theorems.hex_49.hex_6a.Thm_PI_BICNZ_betaInfCoefNZ_of_limits
import Theorems.hex_57.hex_6f.Thm_PI_BICNZ_lim_leftLimit
import Theorems.hex_3f.hex_3e.Thm_PI_BICNZ_lim_rightLimit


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
theorem _root_.solution (hS : Formalism.FourierDecayAlt.ThreeDimData.SchurH) : Formalism.MainNotions.S.Pv.BetaCut.BetaInfCoefNZ :=
  betaInfCoefNZ_of_limits hS lim_leftLimit lim_rightLimit
end PI.BICNZ

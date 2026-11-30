-- Prove2me | solution 1 for PI.PC.psiUpperBound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T10:43:42.493171+00:00
-- url     : https://prove2.me/submissions/8985ba50-4f35-4898-8c11-3bd1798be3d3

import Mathlib
import Definitions.hex_f1.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_PrimeCountBoundOf
import Definitions.hex_f3.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_LogFactorialEqSumOfLe
import Definitions.hex_7a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_LogFactorialLe
import Definitions.hex_a6.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_PsiUpperBoundOfLtThirtyMulSixPow
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_PsiLowerBoundHolds
import Theorems.hex_2e.hex_0a.Thm_PI_PC_chUpper_of
import Theorems.hex_c6.hex_32.Thm_PI_PC_chebyshevConstantNumeric
import Theorems.hex_6d.hex_c1.Thm_PI_PC_dUpper
import Theorems.hex_4b.hex_d1.Thm_PI_PC_sandwich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.PC
namespace PI.PC
theorem _root_.solution : CHUpper := chUpper_of chebyshevConstantNumeric dUpper sandwich
end PI.PC

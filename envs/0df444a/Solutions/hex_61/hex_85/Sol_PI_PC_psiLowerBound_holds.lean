-- Prove2me | solution 1 for PI.PC.psiLowerBound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T10:43:40.393139+00:00
-- url     : https://prove2.me/submissions/d5b3f167-cdd1-4bd9-99c8-cacdfe366e57

import Mathlib
import Definitions.hex_f1.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_PrimeCountBoundOf
import Definitions.hex_f3.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_LogFactorialEqSumOfLe
import Definitions.hex_7a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_LogFactorialLe
import Definitions.hex_a6.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_PsiUpperBoundOfLtThirtyMulSixPow
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_PsiLowerBoundHolds
import Theorems.hex_0e.hex_86.Thm_PI_PC_chLower_of
import Theorems.hex_c6.hex_32.Thm_PI_PC_chebyshevConstantNumeric
import Theorems.hex_c9.hex_9e.Thm_PI_PC_dLower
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
theorem _root_.solution : CHLower := chLower_of chebyshevConstantNumeric dLower sandwich
end PI.PC

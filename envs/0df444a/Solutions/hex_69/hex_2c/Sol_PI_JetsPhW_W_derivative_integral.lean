-- Prove2me | solution 1 for PI.JetsPhW.W.derivative_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T10:01:24.362681+00:00
-- url     : https://prove2.me/submissions/059c38ce-688c-4d6d-b60d-48075c8250d2

import Definitions.hex_e7.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_TwoUnit
import Definitions.hex_0b.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_ExpLog
import Definitions.hex_de.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_CoeffPowEqZeroOfDegreeLt
import Definitions.hex_aa.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_ChainSt
import Theorems.hex_c9.hex_41.Thm_PI_JetsPhW_W_intMv_subst_X
import Theorems.hex_43.hex_8e.Thm_PI_JetsPhW_W_intMv_mul
import Theorems.hex_93.hex_0e.Thm_PI_JetsPhW_W_intMv_pderiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.JetsPhW PI.JetsPhW.W
open PI.JetsPhW
namespace PI.JetsPhW.W
theorem _root_.solution : Dint := fun _ _ _ i _ _ hv hf => intMv_mul (intMv_subst_X hv i) (intMv_pderiv i hf)
end PI.JetsPhW.W

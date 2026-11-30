-- Prove2me | solution 1 for PI.LocMassTypL.index_formula_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:33:51.794149+00:00
-- url     : https://prove2.me/submissions/2a367bb5-f0aa-4ae8-8100-bdbe45bd1d8d

import Definitions.hex_16.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_CongruenceLiftOfBasis
import Definitions.hex_12.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxTop
import Definitions.hex_57.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IndexFormulaOfSplit
import Theorems.hex_58.hex_67.Thm_PI_LocMassTypL_congruence_lift_of_split
import Theorems.hex_a0.hex_d6.Thm_PI_LocMassTypW_index_formula_of_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.LocMassTypL
open PI.LocMassTypW
namespace PI.LocMassTypL
theorem _root_.solution (hS : SplitR) (hU : KUnip1) : StepIdx :=
  index_formula_of_lift (congruence_lift_of_split hS) hU
end PI.LocMassTypL

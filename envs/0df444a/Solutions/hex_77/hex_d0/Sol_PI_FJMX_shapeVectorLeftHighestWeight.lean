-- Prove2me | solution 1 for PI.FJMX.shapeVectorLeftHighestWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:48:26.558124+00:00
-- url     : https://prove2.me/submissions/6ae173fa-f458-4d33-a7d7-f9d133a90804

import Definitions.hex_41.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_IsDiagonalBlockIndexRightOfPositiveRoot
import Definitions.hex_a2.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_LoweringPartRightActionInlInr
import Definitions.hex_2e.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ExistFin
import Theorems.hex_e5.hex_c5.Thm_PI_FJMX_vecHW1_of
import Theorems.hex_ba.hex_af.Thm_PI_FJM_leftDiagonalActionFormula
import Theorems.hex_a4.hex_c4.Thm_PI_FJM_leftOffDiagonalActionFormula
import Theorems.hex_b9.hex_ac.Thm_PI_WFJM_leftDiagonalActionFormula
import Theorems.hex_13.hex_19.Thm_PI_WFJM_leftOffDiagonalActionFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.FJMX
namespace PI.FJMX
theorem _root_.solution : PI.FJM.VecHW1 := vecHW1_of PI.FJM.leftDiagonalActionFormula PI.FJM.leftOffDiagonalActionFormula
end PI.FJMX

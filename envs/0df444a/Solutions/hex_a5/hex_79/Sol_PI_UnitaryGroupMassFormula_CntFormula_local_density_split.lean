-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.local_density_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:50:19.355237+00:00
-- url     : https://prove2.me/submissions/382bd9c8-3ff8-474d-ab1e-423e28279670

import Mathlib
import Definitions.hex_8c.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSB
import Definitions.hex_34.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSO
import Definitions.hex_c9.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DoubleSumEqDotProduct
import Definitions.hex_52.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSTop
import Theorems.hex_21.hex_9b.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_locDensSplit_of__ac8b71f03675
import Theorems.hex_cd.hex_0a.Thm_PI_UnitaryGroupMassFormula_CntFormula_adapted_coords_self_dual
import Theorems.hex_ce.hex_cc.Thm_PI_UnitaryGroupMassFormula_CntFormula_count_bijection
import Theorems.hex_fa.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_integral_split_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution : LocDensSplit :=
  locDensSplit_of' integral_split_count adapted_coords_self_dual count_bijection
end PI.UnitaryGroupMassFormula.CntFormula

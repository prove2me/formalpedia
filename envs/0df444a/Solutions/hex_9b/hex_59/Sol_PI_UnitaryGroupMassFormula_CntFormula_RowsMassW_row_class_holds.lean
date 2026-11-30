-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.row_class_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:50:45.820195+00:00
-- url     : https://prove2.me/submissions/8ffe7485-343d-4131-984e-93365cc8c509

import Mathlib
import Definitions.hex_bb.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TraceOneUnramified
import Definitions.hex_f5.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowUnitCondition
import Definitions.hex_84.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassHolds
import Theorems.hex_0e.hex_83.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowZUnitPf_row_unit_condition
import Theorems.hex_ed.hex_e5.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rowClass_of_zunit
import Theorems.hex_2e.hex_3b.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_row_unit_condition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution : RowClass := rowClass_of_zunit row_unit_condition
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW

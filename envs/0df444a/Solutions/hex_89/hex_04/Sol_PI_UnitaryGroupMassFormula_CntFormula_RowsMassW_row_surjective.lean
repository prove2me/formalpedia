-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.row_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:37:07.43817+00:00
-- url     : https://prove2.me/submissions/b64c023c-2d3c-4a84-aaf1-bc3d751baca7

import Mathlib
import Definitions.hex_09.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowSurjOfGenus
import Definitions.hex_58.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodularOneGenus
import Definitions.hex_30.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowSurjective
import Theorems.hex_7d.hex_af.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rowSurj_of_genus
import Theorems.hex_96.hex_02.Thm_PI_UnitaryGroupMassFormula_CntFormula_UG_unimodular_one_genus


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
theorem _root_.solution : RowSurj := rowSurj_of_genus PI.UnitaryGroupMassFormula.CntFormula.UG.unimodular_one_genus
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW

-- Prove2me | solution 1 for P2M_LateralTheory_Fin_MatrixUnits__intersectionNumber_baseChange_11fc6771358f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:05:28.283978+00:00
-- url     : https://prove2.me/submissions/10f67d50-30b8-4e6f-9e3c-eefae652ca41

import Definitions.hex_25.hex_40.Def_Development_EtaleCohomology_DivisorCycles_MatUnitsOf
import Definitions.hex_31.hex_f5.Def_Development_EtaleCohomology_DivisorCycles_FinMatUnits
import Theorems.hex_9d.hex_9f.Thm_P2M_LateralTheory_Fin_MatrixUnits__etale_matrix_units_system_of_key_0d0ff915aeda

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.MatrixUnits₂
namespace LateralTheory.Fin.MatrixUnits₂
theorem _root_.solution : LateralTheory.DivDb.MatrixUnits₂ := etale_matrix_units_system_of_key
end LateralTheory.Fin.MatrixUnits₂

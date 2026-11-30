-- Prove2me | solution 1 for LateralTheory.Fin.Semis.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:01:11.655734+00:00
-- url     : https://prove2.me/submissions/c214769f-e6fe-4154-a9aa-ed52c28edc34

import Definitions.hex_a3.hex_22.Def_Development_EtaleCohomology_DivisorCycles_SemisPf
import Definitions.hex_5e.hex_2d.Def_Development_EtaleCohomology_DivisorCycles_FinSemis
import Theorems.hex_f2.hex_05.Thm_LateralTheory_Fin_Semis_etale_semisimplicity_instance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.Semis
namespace LateralTheory.Fin.Semis
theorem _root_.solution : LateralTheory.DivDb.Semis := etale_semisimplicity_instance
end LateralTheory.Fin.Semis

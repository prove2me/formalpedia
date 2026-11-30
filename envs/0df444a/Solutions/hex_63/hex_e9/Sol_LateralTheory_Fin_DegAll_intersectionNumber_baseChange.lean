-- Prove2me | solution 1 for LateralTheory.Fin.DegAll.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:01:28.245181+00:00
-- url     : https://prove2.me/submissions/fb648552-b282-4364-ab6d-f85980d8e5a5

import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2
import Definitions.hex_e7.hex_9f.Def_Development_EtaleCohomology_DivisorCycles_EntriesCont
import Definitions.hex_63.hex_52.Def_Development_EtaleCohomology_DivisorCycles_FinDegAll
import Theorems.hex_e3.hex_62.Thm_LateralTheory_Fin_DegAll_etale_rep_image_degree_bound_all_holds_assembled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.DegAll
namespace LateralTheory.Fin.DegAll
theorem _root_.solution : LateralTheory.DivDb.DegAll := etale_rep_image_degree_bound_all_holds_assembled
end LateralTheory.Fin.DegAll

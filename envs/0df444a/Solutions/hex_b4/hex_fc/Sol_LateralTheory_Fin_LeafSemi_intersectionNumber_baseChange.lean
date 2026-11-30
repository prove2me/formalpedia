-- Prove2me | solution 1 for LateralTheory.Fin.LeafSemi.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:48.141491+00:00
-- url     : https://prove2.me/submissions/1a2a9fe7-250f-4050-8527-bc3ef75f9840

import Definitions.hex_7e.hex_13.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSemiPf
import Definitions.hex_96.hex_8d.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafSemi
import Theorems.hex_42.hex_42.Thm_LateralTheory_Fin_LeafSemi_etale_purity_semilocal_of_reduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafSemi
namespace LateralTheory.Fin.LeafSemi
theorem _root_.solution : LateralTheory.CohomologicalPurity.LeafSemi := etale_purity_semilocal_of_reduction
end LateralTheory.Fin.LeafSemi

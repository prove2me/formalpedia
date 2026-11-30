-- Prove2me | solution 1 for LateralTheory.Fin.EtaleChapterDThree.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:17:52.373154+00:00
-- url     : https://prove2.me/submissions/7665ea61-4a0f-4667-b9b8-74b6fdb0211f

import Definitions.hex_71.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_ValSuccAbove
import Definitions.hex_35.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleCohomologyThirdStatementHolds
import Theorems.hex_cd.hex_ab.Thm_LateralTheory_Fin_EtaleChapterDThree_etale_cohomology_third_statement_holds_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleChapterDThree
namespace LateralTheory.Fin.EtaleChapterDThree
theorem _root_.solution : LateralTheory.E.EtaleChapterDThree := etale_cohomology_third_statement_holds_alt
end LateralTheory.Fin.EtaleChapterDThree

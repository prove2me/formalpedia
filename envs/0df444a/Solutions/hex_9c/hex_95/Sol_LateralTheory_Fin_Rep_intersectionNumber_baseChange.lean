-- Prove2me | solution 1 for LateralTheory.Fin.Rep.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:07:39.717609+00:00
-- url     : https://prove2.me/submissions/9fdc1ec4-ca03-4cbe-8355-7fbeccbad114

import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
import Definitions.hex_f6.hex_66.Def_Development_EtaleCohomology_DivisorCycles_FinRep
import Theorems.hex_dc.hex_76.Thm_LateralTheory_Fin_Rep_etale_representation_realization_instance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.Rep
namespace LateralTheory.Fin.Rep
theorem _root_.solution : LateralTheory.DivDb.Rep := etale_representation_realization_instance
end LateralTheory.Fin.Rep

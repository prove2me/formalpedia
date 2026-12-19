-- Prove2me | solution 1 for CrystallineSemistableComparison.crystallineComparison.endEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T14:42:47.39794+00:00
-- url     : https://prove2.me/submissions/b5e288dd-ec26-4266-ade1-c834f8049488

import Definitions.hex_43.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_EndExOf
import Definitions.hex_eb.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SumCoord
import Definitions.hex_29.hex_8d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_EndEx
import Theorems.hex_b1.hex_0a.Thm_CrystallineSemistableComparison_Pb_pSeam
import Theorems.hex_26.hex_05.Thm_CrystallineSemistableComparison_crystallineComparison_endEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison
namespace CrystallineSemistableComparison.crystallineComparison
theorem _root_.solution : EndEx := endEx_of Pb.pSeam
end CrystallineSemistableComparison.crystallineComparison

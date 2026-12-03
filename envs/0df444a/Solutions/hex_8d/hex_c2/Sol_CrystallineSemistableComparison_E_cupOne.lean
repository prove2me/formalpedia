-- Prove2me | solution 1 for CrystallineSemistableComparison.E.cupOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:08.418439+00:00
-- url     : https://prove2.me/submissions/97c3531d-b9ba-4758-b580-d8fd4499a2ae

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_7e.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_CupLeib
import Theorems.hex_d7.hex_c8.Thm_CrystallineSemistableComparison_P_cup_ring


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH
namespace CrystallineSemistableComparison.E
theorem _root_.solution : CupOne := fun _ _ _ _ A p x => ((CrystallineSemistableComparison.P.cup_ring A).1 p x).2
end CrystallineSemistableComparison.E

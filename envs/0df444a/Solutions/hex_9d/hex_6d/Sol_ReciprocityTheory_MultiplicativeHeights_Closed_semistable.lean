-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.Closed.semistable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:49:13.377202+00:00
-- url     : https://prove2.me/submissions/d934975f-0fe3-4b76-bb3e-680be488939d

import Definitions.hex_5c.hex_f8.Def_ReciprocityTheory_SemistableReduction_SemiDeg
import Definitions.hex_c9.hex_d3.Def_ReciprocityTheory_SemistableReduction_SemiContract
import Definitions.hex_e8.hex_76.Def_ReciprocityTheory_SemistableReduction_LatAll
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Theorems.hex_3a.hex_fc.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_semiPoint
import Theorems.hex_b6.hex_5c.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_degAdd
import Theorems.hex_4f.hex_fe.Thm_ReciprocityTheory_MultiplicativeHeights_semiContract_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed
open ReciprocityTheory.MultiplicativeHeights
namespace ReciprocityTheory.MultiplicativeHeights.Closed
theorem _root_.solution : SemistableStatement := semiContract_holds semiPoint degAdd
end ReciprocityTheory.MultiplicativeHeights.Closed

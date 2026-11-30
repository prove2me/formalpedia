-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.Closed.sphereLinLog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T16:50:00.002481+00:00
-- url     : https://prove2.me/submissions/60315985-e3af-42e0-8e80-52a798557b6e

import Definitions.hex_26.hex_45.Def_ReciprocityTheory_SemistableReduction_SJCore
import Definitions.hex_89.hex_c3.Def_ReciprocityTheory_SemistableReduction_SjHolds
import Definitions.hex_02.hex_9e.Def_ReciprocityTheory_SemistableReduction_LagrangeIdealLiftsFact
import Definitions.hex_a5.hex_f4.Def_ReciprocityTheory_SemistableReduction_HeightLowerBound
import Definitions.hex_50.hex_f4.Def_ReciprocityTheory_SemistableReduction_IntCores
import Definitions.hex_f4.hex_30.Def_ReciprocityTheory_SemistableReduction_TorusMean
import Definitions.hex_8b.hex_7f.Def_ReciprocityTheory_SemistableReduction_TorusLex
import Definitions.hex_32.hex_9c.Def_ReciprocityTheory_SemistableReduction_GramOfLinearOrder
import Definitions.hex_0b.hex_4a.Def_ReciprocityTheory_SemistableReduction_SphereTorus
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Theorems.hex_22.hex_cc.Thm_ReciprocityTheory_MultiplicativeHeights_sjCore_holds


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
theorem _root_.solution : SphereLinLogStatement := sjCore_holds
end ReciprocityTheory.MultiplicativeHeights.Closed

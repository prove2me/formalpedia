-- Prove2me | solution 1 for DiscreteGroups.T1.G.rGrowthPiJ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:46:40.271941+00:00
-- url     : https://prove2.me/submissions/696796af-4303-4766-bbb2-989ad5f74f08

import Definitions.hex_ef.hex_c6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CutTailC
import Definitions.hex_51.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_KerSplitLIntSub
import Definitions.hex_d3.hex_a8.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_DomOneMeasure
import Definitions.hex_38.hex_b0.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_RGrowthJ
import Theorems.hex_9f.hex_7a.Thm_DiscreteGroups_T1_G_domOne
import Theorems.hex_26.hex_1f.Thm_DiscreteGroups_T1_G_growth_of_ellipticFormula
import Theorems.hex_f6.hex_76.Thm_DiscreteGroups_T1_G_kerSplit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.Rg.BcB.Desc
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
namespace DiscreteGroups.T1.G
theorem _root_.solution (hU : PiVecEx → PiInv → UncutHalf) (hT : PiVecEx → PiInv → CutTail2) : RGrowthPiJ :=
  fun hE hS hV hI => growth_of_ellipticFormula hE hS domOne kerSplit (hU hV hI) (hT hV hI)
end DiscreteGroups.T1.G

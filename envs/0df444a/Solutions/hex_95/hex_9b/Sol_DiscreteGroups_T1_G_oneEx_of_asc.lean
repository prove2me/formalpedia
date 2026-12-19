-- Prove2me | solution 1 for DiscreteGroups.T1.G.oneEx_of_asc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T04:13:48.436806+00:00
-- url     : https://prove2.me/submissions/e35a0f85-3982-4cee-bdba-282d0ff62010

import Definitions.hex_42.hex_f7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ThetaFixOfOfMult
import Definitions.hex_56.hex_97.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IsDiscreteOfNorm
import Definitions.hex_56.hex_20.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UnitOf
import Definitions.hex_d8.hex_2b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CuspidalMultiplicityOne
import Definitions.hex_01.hex_77.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ThetaFixTop
import Theorems.hex_c9.hex_75.Thm_DiscreteGroups_T1_G_thetaFixOf
import Theorems.hex_7b.hex_f4.Thm_DiscreteGroups_T1_Desc_unitOf
import Theorems.hex_82.hex_45.Thm_DiscreteGroups_T1_G_oneEx_of
import Theorems.hex_31.hex_6f.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_SZ_T1
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
namespace DiscreteGroups.T1.G
theorem _root_.solution (hA : PositivityTheory.Rg.BcB.F.Rig.ThetaOfAsc) : PositivityTheory.Rg.BcB.Desc.OneEx :=
  oneEx_of thetaFixOf DiscreteGroups.T1.Desc.unitOf hA
end DiscreteGroups.T1.G

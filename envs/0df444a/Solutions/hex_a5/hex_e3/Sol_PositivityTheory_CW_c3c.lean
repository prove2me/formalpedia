-- Prove2me | solution 1 for PositivityTheory.CW.c3c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:48.298304+00:00
-- url     : https://prove2.me/submissions/bdf8e77f-3876-4bb5-a848-a7194eb75cf2

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_e9.hex_fb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_C3C
import Theorems.hex_be.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_exists_khw
import Theorems.hex_1d.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_isKUnitary_of_isInfUnitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.CW
namespace PositivityTheory.CW
theorem _root_.solution : KStableHighestWeightVector := by
  intro n ε V _ _ E hgl hun S hfd hS hne
  obtain ⟨w, hw, hw0, μ, hμ⟩ := ReciprocityTheory.ChartRestriction.DS.exists_khw hgl (ReciprocityTheory.ChartRestriction.DS.isKUnitary_of_isInfUnitary hun) hfd hS hne
  exact ⟨w, μ, hw, hw0, hμ⟩
end PositivityTheory.CW

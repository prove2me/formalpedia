-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TopFinal.besselNVG_of_nv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T17:02:05.056416+00:00
-- url     : https://prove2.me/submissions/24b048b0-8143-4034-86f7-da418092ac41

import Definitions.hex_4f.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_BesselNV
import Definitions.hex_3b.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ParitySignEqGapSign
import Definitions.hex_eb.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroTop
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Definitions.hex_09.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_BesselNVGOfNv
import Theorems.hex_f2.hex_51.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TopFinal_bAtTarget_of
import Theorems.hex_5e.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TopNV_besselNVG_of
import Theorems.hex_72.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiAll
import Theorems.hex_c7.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_sigZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TopFinal
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TopFinal
theorem _root_.solution (hNV : NVStatement) : TopNV.BesselNVG :=
  TopNV.besselNVG_of (bAtTarget_of hNV) (sigZero fun m => S7.psiAll (n := m))
end ReciprocityTheory.ChartRestriction.DS.Lap.TopFinal

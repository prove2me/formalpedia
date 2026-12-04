-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.nv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:32:39.513467+00:00
-- url     : https://prove2.me/submissions/e52f5cb7-be8e-499e-92e2-27dc17445f99

import Definitions.hex_3b.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ParitySignEqGapSign
import Definitions.hex_2b.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_StepIBase
import Definitions.hex_1d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ImportsAlt
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Definitions.hex_d8.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Imports
import Theorems.hex_e8.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_stepIBase
import Theorems.hex_66.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDeriv_decDeriv
import Theorems.hex_53.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_nv_of
import Theorems.hex_86.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (hIS : S0.IntSStatement) : NVStatement :=
  nv_of Base.stepIBase step hIS S0.DecDeriv.decDeriv
end ReciprocityTheory.ChartRestriction.DS.Lap

-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.aStepSucc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:14:42.81813+00:00
-- url     : https://prove2.me/submissions/41d6737b-4612-4f67-b423-dc3cf7d749c7

import Definitions.hex_ae.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_AStepFin
import Definitions.hex_1d.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_AStepSuccOf
import Theorems.hex_c9.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_aStep_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
namespace ReciprocityTheory.ChartRestriction.DS.Xi
theorem _root_.solution (hB2 : InductiveHeisenbergInputs) (hIW : IW) (hT : TLeft) (hF : FormulaF) (hCH : CH) : AStepSucc := by
  intro k r r' hr hk hA
  subst hr
  exact StepA.aStep_fin hB2 hIW hT hF hCH k r' hk hA
end ReciprocityTheory.ChartRestriction.DS.Xi

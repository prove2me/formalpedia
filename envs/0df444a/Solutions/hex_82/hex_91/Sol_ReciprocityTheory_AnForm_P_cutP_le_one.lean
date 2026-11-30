-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.cutP_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:38:44.203217+00:00
-- url     : https://prove2.me/submissions/e9793287-6aa7-49b6-bdc8-45867513b1b4

import Definitions.hex_45.hex_14.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChart
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Theorems.hex_18.hex_db.Thm_P2M_ReciprocityTheory_AnForm_P_cut__nonneg_8456144364f1
import Theorems.hex_0b.hex_8d.Thm_P2M_ReciprocityTheory_AnForm_P_cut__le_one_2743b7a9a6f4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory Metric ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {e : ℕ} (z : Fin e → ℂ) : cutP z ≤ 1 := by
  unfold cutP
  exact Finset.prod_le_one (fun i _ => sub_nonneg.mpr (cutψ_le_one _))
    (fun i _ => by linarith [cutψ_nonneg (‖z i‖ ^ 2)])
end ReciprocityTheory.AnForm.P

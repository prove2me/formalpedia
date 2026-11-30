-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.fsGk_fsQ_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:41:16.112906+00:00
-- url     : https://prove2.me/submissions/f98ccdfd-a3f8-4569-9d09-f3e0119c89fa

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Theorems.hex_21.hex_0f.Thm_ReciprocityTheory_AnForm_P_fsGk_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (k : Fin 2) {w : Fin 1 → ℂ} (hw : k = 1 → w 0 ≠ 0) :
    0 ≤ fsGk k (fsQ w) := by
  exact fsGk_nonneg k (by unfold fsQ; positivity)
    (fun h => by unfold fsQ; exact pow_pos (norm_pos_iff.mpr (hw h)) 2)
end ReciprocityTheory.AnForm.P

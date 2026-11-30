-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.projectiveLineLogLog_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:49:57.434511+00:00
-- url     : https://prove2.me/submissions/5ee5e634-6781-4fdb-bc7f-8c04614445be

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Theorems.hex_1d.hex_19.Thm_ReciprocityTheory_AnForm_P_projectiveLine_isRegFamily
import Theorems.hex_81.hex_c9.Thm_ReciprocityTheory_AnForm_P_projectiveLine_isRegFamilyC2
import Theorems.hex_f5.hex_f5.Thm_ReciprocityTheory_AnForm_P_logNormSec_nonpos
import Theorems.hex_f7.hex_cb.Thm_ReciprocityTheory_AnForm_P_singWeight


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
theorem _root_.solution : ProjectiveLineLogLogInhabited :=
  ⟨fun y => logNormSec_nonpos y, singWeight, 2, T0, projectiveLine_isRegFamily, projectiveLine_isRegFamilyC2⟩
end ReciprocityTheory.AnForm.P

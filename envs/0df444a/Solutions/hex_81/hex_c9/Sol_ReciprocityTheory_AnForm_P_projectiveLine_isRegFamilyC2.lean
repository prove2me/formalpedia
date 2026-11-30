-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.projectiveLine_isRegFamilyC2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:36:58.126969+00:00
-- url     : https://prove2.me/submissions/fbf83ecd-f8be-4675-b276-961008d1c45c

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Theorems.hex_72.hex_0b.Thm_ReciprocityTheory_AnForm_P_regFamilyC2_of_chart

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
theorem _root_.solution : IsRegFamilyC2 p1 projectiveLinePairSection llw llT :=
  fun j K hK hKc => regFamilyC2_of_chart j K hK hKc
end ReciprocityTheory.AnForm.P

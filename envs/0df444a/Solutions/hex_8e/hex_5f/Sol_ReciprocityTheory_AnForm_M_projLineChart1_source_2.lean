-- Prove2me | solution 2 for ReciprocityTheory.AnForm.M.projLineChart1_source
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:35:00.603285+00:00
-- url     : https://prove2.me/submissions/c2f84edc-5b3f-47ed-9d5f-bae371eae5a9

import Definitions.hex_27.hex_51.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffOnFubiniStudyProfileInvNormSqFirst
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory OnePoint Filter Topology
noncomputable section
theorem solution : projectiveLineChartAtInfinity.source = {x | x ≠ ((0 : ℂ) : OnePoint ℂ)} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

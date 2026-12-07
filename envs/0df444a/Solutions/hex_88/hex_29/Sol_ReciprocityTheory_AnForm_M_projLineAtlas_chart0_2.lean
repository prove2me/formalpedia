-- Prove2me | solution 2 for ReciprocityTheory.AnForm.M.projLineAtlas_chart0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:05.134146+00:00
-- url     : https://prove2.me/submissions/b04d8a80-2b46-49a8-8744-a2a4e1905f8b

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
theorem solution : p1.chart (0 : Fin 2) = projectiveLineChartAtZero := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

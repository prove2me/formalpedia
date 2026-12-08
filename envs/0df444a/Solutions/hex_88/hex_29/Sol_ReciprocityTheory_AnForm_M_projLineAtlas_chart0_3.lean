-- Prove2me | solution 3 for ReciprocityTheory.AnForm.M.projLineAtlas_chart0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:13.244804+00:00
-- url     : https://prove2.me/submissions/130b3dbe-fae3-411a-8e49-71faff050184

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold projectiveLineChartAtZero; first | rfl | omega | ring | norm_num | simp_all | grind)

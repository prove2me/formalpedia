-- Prove2me | solution 3 for ReciprocityTheory.AnForm.M.projLine_continuous_normSq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:26:28.623723+00:00
-- url     : https://prove2.me/submissions/6a90ab04-b608-4c30-bbbb-ca7e400f2203

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_27.hex_51.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffOnFubiniStudyProfileInvNormSqFirst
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
theorem solution : Continuous (fun w : Fin 1 → ℂ => ‖w 0‖ ^ 2) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop

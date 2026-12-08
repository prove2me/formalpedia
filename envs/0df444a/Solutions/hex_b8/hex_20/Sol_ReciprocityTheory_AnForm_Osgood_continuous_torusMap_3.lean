-- Prove2me | solution 3 for ReciprocityTheory.AnForm.Osgood.continuous_torusMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:10.32301+00:00
-- url     : https://prove2.me/submissions/a358861a-b86e-48a2-947f-316468f14bb4

import Mathlib
import Definitions.hex_20.hex_b0.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_OsgoodA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.Osgood
open Complex Metric MeasureTheory Set Filter Topology
open scoped Real
theorem solution {n : ℕ} (c : Fin n → ℂ) (r : ℝ) :
    Continuous (torusMap c (fun _ => r)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold torusMap; first | fun_prop | continuity | measurability | simp_all | aesop)

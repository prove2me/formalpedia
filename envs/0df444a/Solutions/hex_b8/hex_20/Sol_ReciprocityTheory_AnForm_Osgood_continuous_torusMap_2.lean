-- Prove2me | solution 2 for ReciprocityTheory.AnForm.Osgood.continuous_torusMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:51:06.170346+00:00
-- url     : https://prove2.me/submissions/fea01da0-8c19-42bd-9944-b7a7c82a83f7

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)

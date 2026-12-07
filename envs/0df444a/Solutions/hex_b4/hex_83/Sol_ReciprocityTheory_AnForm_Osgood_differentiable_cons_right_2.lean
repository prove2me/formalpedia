-- Prove2me | solution 2 for ReciprocityTheory.AnForm.Osgood.differentiable_cons_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:45:39.160921+00:00
-- url     : https://prove2.me/submissions/448a6dde-a8c9-40d0-9db2-35b4ebb74e6d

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
theorem solution {n : ℕ} (x : ℂ) :
    Differentiable ℂ (fun y : Fin n → ℂ => (Fin.cons x y : Fin (n + 1) → ℂ)) := by 
  first | fun_prop | exact differentiable_const _ | exact differentiable_id | exact contDiff_const | exact contDiff_id

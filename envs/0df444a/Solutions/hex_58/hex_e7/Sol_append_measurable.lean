-- Prove2me | solution 1 for append_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:15:20.87385+00:00
-- url     : https://prove2.me/submissions/5c340648-e4f1-4a35-adac-fcbc7a34be34

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler

set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution {d : ℕ} (x : Fin d → ℝ) : Measurable (append x) := by
  unfold append
  apply measurable_pi_lambda
  intro
  split
  · fun_prop
  fun_prop

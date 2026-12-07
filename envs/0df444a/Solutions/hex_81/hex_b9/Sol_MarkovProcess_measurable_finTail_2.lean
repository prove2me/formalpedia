-- Prove2me | solution 2 for MarkovProcess.measurable_finTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:29.202225+00:00
-- url     : https://prove2.me/submissions/d59b73bb-c57b-4e6b-bf52-16a4430269b3

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
import Mathlib

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal
theorem solution {n : ℕ} :
    Measurable (Fin.tail : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const

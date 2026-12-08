-- Prove2me | solution 3 for MarkovProcess.measurable_finTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:53:43.332486+00:00
-- url     : https://prove2.me/submissions/c7527ce8-d26a-4c64-9eca-a6080e3bc529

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop

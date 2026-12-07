-- Prove2me | solution 2 for Complex.differentiableAt_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:45:12.068119+00:00
-- url     : https://prove2.me/submissions/c6b15b3c-e248-4b69-ba90-ba5eed1bf789

/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
### Auxiliary lemmas
-/

open Complex
theorem solution (x : ℝ) : DifferentiableAt ℝ ofReal x := by 
  first | fun_prop | exact differentiable_const _ | exact differentiable_id | exact contDiff_const | exact contDiff_id

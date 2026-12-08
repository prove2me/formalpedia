-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopCoeNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:40.34852+00:00
-- url     : https://prove2.me/submissions/d60f4957-8c87-4c7e-8285-27ea8f06cb0d

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s : NNReal) : (s : WithTop NNReal) ≠ ⊤ := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop

-- Prove2me | solution 1 for PauliWeylQuantumRicci.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T17:39:20.164678+00:00
-- url     : https://prove2.me/submissions/a3fe5733-dbde-4c76-a4c7-6e675eb485b5

import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith

theorem solution (a : Int) : 0 ≤ a * a := by
  exact mul_self_nonneg a

-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.ring_minus
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:42:00.893024+00:00
-- url     : https://prove2.me/submissions/a16ff5d9-27c3-4818-acba-6774b573640a

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution {R : Type} [Ring R] {a l k E x y z : R} (h : a * k = z) (h' : E * a = a * E) :
    a * ((l + E * k) * x + y) = a * (l * x + y) + E * (z * x) := by
  rw [← h]
  simp only [add_mul, mul_add, ← mul_assoc]
  rw [h']
  exact add_right_comm _ _ _

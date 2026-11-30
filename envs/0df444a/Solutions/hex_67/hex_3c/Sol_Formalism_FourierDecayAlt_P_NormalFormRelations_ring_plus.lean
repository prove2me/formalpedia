-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.ring_plus
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:40:19.754503+00:00
-- url     : https://prove2.me/submissions/0e36b324-09a6-4e19-bde7-7923e6229fea

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution {R : Type} [Ring R] {a l k E x y z : R} (h : a * k = z) (h' : E * z = z * E) :
    a * ((l + k * E) * x + y) = a * (l * x + y) + E * (z * x) := by
  rw [add_mul l (k * E) x, add_assoc (l * x) (k * E * x) y, add_comm (k * E * x) y, ← add_assoc (l * x) y (k * E * x), mul_add a (l * x + y) (k * E * x), ← mul_assoc a (k * E) x, ← mul_assoc a k E, h, ← h', mul_assoc E z x]

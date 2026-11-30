-- Prove2me | solution 1 for Kyprianou.Ch05.creepingPositiveMultiplesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:56:37.281796+00:00
-- url     : https://prove2.me/submissions/0d2ef4c0-e962-4f6d-842a-f545b817149e

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
/-- Induction using supermultiplicativity and positivity. -/
theorem solution (p : ℝ → ℝ)
    (hMul : ∀ x y : ℝ, 0 < x → 0 < y → p x * p y ≤ p (x + y))
    (h : ℝ) (hh : 0 < h) (hp : 0 < p h) :
    ∀ n : ℕ, 0 < p ((n.succ : ℝ) * h) := by
  intro n
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    have hx : 0 < (n.succ : ℝ) * h := mul_pos (by positivity) hh
    have hm := hMul ((n.succ : ℝ) * h) h hx hh
    have hpos := lt_of_lt_of_le (mul_pos ih hp) hm
    have he : (n.succ.succ : ℝ) * h = (n.succ : ℝ) * h + h := by
      push_cast <;> ring
    rw [he]
    exact hpos


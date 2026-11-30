-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.wienerHopfProductAlgebraV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:50:59.91636+00:00
-- url     : https://prove2.me/submissions/a253f04c-bffd-43b6-a499-685b5abd8637

import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-- Recover the product of the ladder exponents from their ratios. -/
theorem solution (p c d u v a b : Complex)
    (hp : p ≠ 0) (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hnorm : u * v = c * p)
    (hfactor : u / a * (v / b) = p / d) :
    a * b = c * d := by
  rw [div_mul_div_comm] at hfactor
  have hcross := (div_eq_div_iff (mul_ne_zero ha hb) hd).mp hfactor
  apply mul_left_cancel₀ hp
  calc
    p * (a * b) = (u * v) * d := hcross.symm
    _ = (c * p) * d := by rw [hnorm]
    _ = p * (c * d) := by ring

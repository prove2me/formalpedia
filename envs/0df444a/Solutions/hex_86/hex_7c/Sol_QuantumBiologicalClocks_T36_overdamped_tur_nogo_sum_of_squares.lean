-- Prove2me | solution 1 for QuantumBiologicalClocks.T36_overdamped_tur_nogo_sum_of_squares
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:18:08.080308+00:00
-- url     : https://prove2.me/submissions/abeb619d-eb37-41db-9d41-b0815a15017a

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
theorem solution (a : Int) (ha : 0 ≤ a) :
    let a2 := a * a
    let lhs := 64 * ((1 + a) * (1 + a)) - 8 * (7 + a) * ((1 - a) * (1 - a))
               + ((1 - a) * (1 - a)) * ((1 - a) * (1 - a))
    let rhs := (a2 - 6 * a - 3) * (a2 - 6 * a - 3) + 192 * a
    lhs = rhs ∧ 0 < rhs := by
  intro a2 lhs rhs
  refine ⟨by simp only [a2, lhs, rhs]; ring, ?_⟩
  simp only [rhs, a2]
  nlinarith [sq_nonneg (a*a - 6*a - 3), sq_nonneg (a-1), sq_nonneg a, mul_self_nonneg (a*a-6*a-3)]

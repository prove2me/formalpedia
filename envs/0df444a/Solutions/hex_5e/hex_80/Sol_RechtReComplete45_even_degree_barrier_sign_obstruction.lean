-- Prove2me | solution 1 for RechtReComplete45.even_degree_barrier_sign_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:02:37.599584+00:00
-- url     : https://prove2.me/submissions/0a8bd775-e728-48d5-8191-9b73dcbff934

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (d : Nat) :
    ¬ (fact (2 * d) ≥ 0 ∧ -fact (2 * d) ≥ 0) := by
  have H : ∀ k, fact k > 0 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => simp only [fact]; exact Int.mul_pos (by omega) ih
  have := H (2*d)
  omega

-- Prove2me | solution 1 for QuantumCRNT.T29_secular_imaginary_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:40:56.814847+00:00
-- url     : https://prove2.me/submissions/52b92808-9e92-453a-845f-240591eede6b

theorem solution (x y : Int) (hx : 0 < x) (him : 2 * x * y = 0) :
    y = 0 := by
  have h2x : 2 * x ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp him with h | h
  · exact absurd h h2x
  · exact h

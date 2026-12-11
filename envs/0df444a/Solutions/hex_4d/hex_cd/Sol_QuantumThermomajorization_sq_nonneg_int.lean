-- Prove2me | solution 1 for QuantumThermomajorization.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:25:30.838874+00:00
-- url     : https://prove2.me/submissions/1b2d3b17-e4ca-4a6a-b2cb-ed485400f658

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have h : (-x) * (-x) = x * x := by grind
    rw [← h]
    exact Int.mul_nonneg hneg hneg

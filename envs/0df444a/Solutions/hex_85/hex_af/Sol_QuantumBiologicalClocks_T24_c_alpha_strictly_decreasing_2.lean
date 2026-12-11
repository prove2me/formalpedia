-- Prove2me | solution 2 for QuantumBiologicalClocks.T24_c_alpha_strictly_decreasing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:18:21.736453+00:00
-- url     : https://prove2.me/submissions/1b49cfc5-590c-47e5-8fac-aacb9c40e635

theorem solution (a1 a2 : Int) (_h1 : 0 ≤ a1) (h12 : a1 < a2) :
    (3 + a2) * (1 + a1) < (3 + a1) * (1 + a2) := by
  have hL : (3 + a2) * (1 + a1) = 3 + 3 * a1 + a2 + a2 * a1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hR : (3 + a1) * (1 + a2) = 3 + 3 * a2 + a1 + a1 * a2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hc : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
  omega

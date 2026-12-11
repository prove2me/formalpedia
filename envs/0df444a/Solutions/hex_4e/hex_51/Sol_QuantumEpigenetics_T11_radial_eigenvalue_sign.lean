-- Prove2me | solution 1 for QuantumEpigenetics.T11_radial_eigenvalue_sign
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:01:37.221206+00:00
-- url     : https://prove2.me/submissions/7cf984f4-469f-41f5-b14e-74c2bdaaa93a

theorem solution (p S d : Int)
    (hhi : S < 2 * p) (hlo : S < d * p) :
    (S - 2 * p) * (d * p - S) < 0 := by
  have h1 : 0 < 2 * p - S := by omega
  have h2 : 0 < d * p - S := by omega
  have h3 : 0 < (2 * p - S) * (d * p - S) := Int.mul_pos h1 h2
  have h4 : (S - 2 * p) * (d * p - S) = -((2 * p - S) * (d * p - S)) := by
    have : S - 2 * p = -(2 * p - S) := by omega
    rw [this, Int.neg_mul]
  omega

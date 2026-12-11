-- Prove2me | solution 2 for QuantumAllostery.T14_allK_ramanujan_ceiling_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:16:19.872113+00:00
-- url     : https://prove2.me/submissions/94a84a7d-d274-427d-9138-8a46b9dcc8c2

theorem solution (s : Int) :
    (s + 1) * (s + 1) + (s * s - 1) = 2 * s * (s + 1) := by
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  have h1 : 2 * s * s = 2 * (s * s) := by ac_rfl
  rw [h1]
  omega

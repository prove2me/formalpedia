-- Prove2me | solution 1 for QuantumSynapticPlasticity.T17_transverse_x_decay_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:50:21.053062+00:00
-- url     : https://prove2.me/submissions/78d35d34-3f66-484f-bedf-cde8c7a21f00

theorem solution (a gp x2 y2 z D : Int) :
    D * ((-2) * a * z - 2 * gp) - ((-2) * a * z * D + 2 * gp * (x2 + y2)) =
      (-2) * gp * (D + x2 + y2) := by
  simp only [Int.mul_sub, Int.mul_add, Int.neg_mul, Int.mul_neg]
  have h1 : D * (2 * a * z) = 2 * a * z * D := Int.mul_comm D (2 * a * z)
  have h2 : D * (2 * gp) = 2 * gp * D := Int.mul_comm D (2 * gp)
  rw [h1, h2]
  omega

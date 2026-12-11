-- Prove2me | solution 1 for QuantumSynapticPlasticity.T24_universal_parabola_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:52:19.645436+00:00
-- url     : https://prove2.me/submissions/f30946a1-ce3d-4eb4-b6c0-727c1c8da225

theorem solution (a gp w z z2 y : Int)
    (heq : a * (1 - z2) * (a * z + gp) = (w * w) * z)
    (hy : y * (a * z + gp) = -(w * z)) :
    (w * y + a * (1 - z2)) * (a * z + gp) = 0 := by
  rw [Int.add_mul, Int.mul_assoc w y (a * z + gp), hy, heq]
  have h : w * -(w * z) = -((w * w) * z) := by rw [Int.mul_neg, Int.mul_assoc]
  omega

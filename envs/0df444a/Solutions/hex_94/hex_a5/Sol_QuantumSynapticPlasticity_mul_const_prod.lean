-- Prove2me | solution 1 for QuantumSynapticPlasticity.mul_const_prod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:48:13.226759+00:00
-- url     : https://prove2.me/submissions/cc64ce25-be56-4425-873c-50d43fdf5f8d

theorem solution (k1 k2 x y : Int) : (k1 * x) * (k2 * y) = (k1 * k2) * (x * y) := by
  rw [Int.mul_assoc, Int.mul_left_comm x k2 y, ← Int.mul_assoc]

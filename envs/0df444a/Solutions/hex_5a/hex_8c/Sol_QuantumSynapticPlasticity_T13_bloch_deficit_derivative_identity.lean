-- Prove2me | solution 1 for QuantumSynapticPlasticity.T13_bloch_deficit_derivative_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:49:19.851836+00:00
-- url     : https://prove2.me/submissions/168a969b-8304-4dc2-ae5c-e58417c51529

theorem solution (a gp w y z : Int) :
    (-2) * (y * (-(a * z + gp) * y - w * z) + z * (a * (1 - z * z) + w * y)) =
      (-2) * a * z * (1 - y * y - z * z) + 2 * gp * (y * y) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_one]
  have h1 : y * (w * z) = z * (w * y) := by rw [Int.mul_left_comm y w z, Int.mul_comm y z, Int.mul_left_comm z w y]
  have h2 : y * (a * z * y) = a * z * (y * y) := by rw [Int.mul_comm y (a * z * y), Int.mul_assoc]
  have h3 : y * (gp * y) = gp * (y * y) := by rw [Int.mul_comm y (gp * y), Int.mul_assoc]
  have h4 : z * (a * (z * z)) = a * z * (z * z) := by rw [Int.mul_left_comm z a (z * z), ← Int.mul_assoc]
  have h5 : z * a = a * z := Int.mul_comm z a
  rw [h1, h2, h3, h4, h5]
  have e1 : 2 * (a * z * (y * y)) = 2 * a * z * (y * y) := by rw [← Int.mul_assoc 2 (a * z) (y * y), ← Int.mul_assoc 2 a z]
  have e2 : 2 * (a * z * (z * z)) = 2 * a * z * (z * z) := by rw [← Int.mul_assoc 2 (a * z) (z * z), ← Int.mul_assoc 2 a z]
  have e3 : 2 * (a * z) = 2 * a * z := by rw [← Int.mul_assoc]
  have e4 : 2 * (gp * (y * y)) = 2 * gp * (y * y) := by rw [← Int.mul_assoc]
  omega

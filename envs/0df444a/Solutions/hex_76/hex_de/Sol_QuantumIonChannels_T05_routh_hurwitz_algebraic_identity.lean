-- Prove2me | solution 1 for QuantumIonChannels.T05_routh_hurwitz_algebraic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:15:30.621561+00:00
-- url     : https://prove2.me/submissions/d8fcba8d-5797-42dc-b37b-16be0373cd69

theorem solution (A y V : Int) :
    (A + 1) * (A * A + V * V + 4 * A + 2 * y) - (A * A + A * y + V * V)
    = A * (A * A + V * V) + 4 * A * (A + 1) + y * (A + 2) := by
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]
  have h1 : A * (4 * A) = 4 * (A * A) := by rw [← Int.mul_assoc, Int.mul_comm A 4, Int.mul_assoc]
  have h2 : A * (2 * y) = 2 * (A * y) := by rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
  have h3 : y * A = A * y := Int.mul_comm y A
  have h4 : y * 2 = 2 * y := Int.mul_comm y 2
  rw [h1, h2, h3, h4]
  omega

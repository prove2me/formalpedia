-- Prove2me | solution 1 for QuantumGeneRegulation.T07_quantum_fano_denominator_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:04:19.832922+00:00
-- url     : https://prove2.me/submissions/4ef05049-0269-458c-83d6-9ab6af662ce6

theorem solution (A g d : Int) :
    (1 + g) * ((A + 2 * g) * (A + 2 * g) + d * d) =
    (1 + g) * (A * A) + 4 * (1 + g) * (A * g) + 4 * (1 + g) * (g * g) + (1 + g) * (d * d) := by
  have sq1 : (A + 2 * g) * (A + 2 * g) = A * A + 4 * (A * g) + 4 * (g * g) := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : A * (2 * g) = 2 * (A * g) := by rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
    have e2 : 2 * g * A = 2 * (A * g) := by rw [Int.mul_assoc, Int.mul_comm g A]
    have e3 : 2 * g * (2 * g) = 4 * (g * g) := by
      rw [Int.mul_assoc, ← Int.mul_assoc g 2 g, Int.mul_comm g 2, Int.mul_assoc 2 g g, ← Int.mul_assoc 2 2]
      rfl
    rw [e1, e2, e3]
    omega
  rw [sq1]
  simp only [Int.mul_add]
  have f1 : (1 + g) * (4 * (A * g)) = 4 * (1 + g) * (A * g) := by
    rw [← Int.mul_assoc, Int.mul_comm (1 + g) 4, Int.mul_assoc]
  have f2 : (1 + g) * (4 * (g * g)) = 4 * (1 + g) * (g * g) := by
    rw [← Int.mul_assoc, Int.mul_comm (1 + g) 4, Int.mul_assoc]
  rw [f1, f2]
  simp only [Int.mul_add, Int.mul_one]

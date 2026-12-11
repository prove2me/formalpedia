-- Prove2me | solution 2 for QuantumGeneRegulation.T21_degradation_raises_bursting_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:07:34.001829+00:00
-- url     : https://prove2.me/submissions/3eac40e8-fee6-4123-b9eb-aa4b3c48c8a5

theorem solution (A g : Int) (hA : 1 ≤ A) (hg : 0 < g) :
    A * (A * (A + 2)) < A * ((A + 2 * g) * (A + 2 * g + 2)) := by
  have h1 : (A + 2 * g) * (A + 2 * g + 2) - A * (A + 2) =
            4 * g * (A + g + 1) := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : A * (2 * g) = 2 * (A * g) := by rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
    have e2 : 2 * g * A = 2 * (A * g) := by rw [Int.mul_assoc, Int.mul_comm g A]
    have e3 : 2 * g * (2 * g) = 4 * (g * g) := by
      rw [Int.mul_assoc, ← Int.mul_assoc g 2 g, Int.mul_comm g 2, Int.mul_assoc 2 g g, ← Int.mul_assoc 2 2]; rfl
    have e4 : 4 * g * A = 4 * (A * g) := by rw [Int.mul_assoc, Int.mul_comm g A]
    have e5 : 4 * g * g = 4 * (g * g) := Int.mul_assoc 4 g g
    rw [e1, e2, e3, e4, e5]
    omega
  have hpos : 0 < 4 * g * (A + g + 1) := Int.mul_pos (by omega) (by omega)
  have h2 : A * ((A + 2 * g) * (A + 2 * g + 2)) - A * (A * (A + 2)) =
            A * (4 * g * (A + g + 1)) := by
    rw [← Int.mul_sub, h1]
  have hpos2 : 0 < A * (4 * g * (A + g + 1)) := Int.mul_pos (by omega) hpos
  omega

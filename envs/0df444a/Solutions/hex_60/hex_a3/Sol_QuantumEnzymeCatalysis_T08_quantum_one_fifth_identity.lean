-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T08_quantum_one_fifth_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:01:27.364306+00:00
-- url     : https://prove2.me/submissions/e23f841b-b63c-463e-a5b7-a770dc7c86fb

theorem solution (s : Int) :
    5 * (4 * (s * s) + 1) - (4 * s + 1) * (4 * s + 1) = 4 * ((s - 1) * (s - 1)) := by
  have sq1 : (4 * s + 1) * (4 * s + 1) = 16 * (s * s) + 8 * s + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have e1 : 4 * s * (4 * s) = 16 * (s * s) := by
      rw [Int.mul_assoc, ← Int.mul_assoc s 4, Int.mul_comm s 4, Int.mul_assoc 4 s s, ← Int.mul_assoc 4 4]; rfl
    rw [e1]; omega
  have sq2 : (s - 1) * (s - 1) = s * s - 2 * s + 1 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  rw [sq1, sq2]; omega

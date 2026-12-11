-- Prove2me | solution 1 for QuantumChemotaxis.T30_cubic_substitution_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:05:21.93276+00:00
-- url     : https://prove2.me/submissions/971e9a2e-b2e5-45d1-adfa-26b895a3ab4b

theorem solution (A : Int) :
    64 * ((2 * A + 2) * ((2 * A + 2) * (2 * A + 2))) -
    325 * (((2 * A + 2) * (2 * A + 2)) * A) +
    416 * ((2 * A + 2) * (A * A)) - 192 * (A * (A * A)) =
    -4 * (37 * (A * (A * A)) + 58 * (A * A) - 59 * A - 128) := by
  have c1 : (2 * A + 2) * (2 * A + 2) = 4 * (A * A) + 8 * A + 4 := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : 2 * A * (2 * A) = 4 * (A * A) := by
      rw [Int.mul_assoc, ← Int.mul_assoc A 2 A, Int.mul_comm A 2, Int.mul_assoc 2 A A, ← Int.mul_assoc 2 2]
      rfl
    have e2 : 2 * A * 2 = 4 * A := by omega
    have e3 : 2 * (2 * A) = 4 * A := by omega
    rw [e1, e2, e3]
    omega
  have c2 : (2 * A + 2) * ((2 * A + 2) * (2 * A + 2)) =
            8 * (A * (A * A)) + 24 * (A * A) + 24 * A + 8 := by
    rw [c1]
    simp only [Int.add_mul, Int.mul_add]
    have e1 : 2 * A * (4 * (A * A)) = 8 * (A * (A * A)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc A 4, Int.mul_comm A 4, Int.mul_assoc 4 A, ← Int.mul_assoc 2 4]
      rfl
    have e2 : 2 * A * (8 * A) = 16 * (A * A) := by
      rw [Int.mul_assoc, ← Int.mul_assoc A 8, Int.mul_comm A 8, Int.mul_assoc 8 A, ← Int.mul_assoc 2 8]
      rfl
    rw [e1, e2]
    omega
  have c3 : ((2 * A + 2) * (2 * A + 2)) * A =
            4 * (A * (A * A)) + 8 * (A * A) + 4 * A := by
    rw [c1]
    simp only [Int.add_mul]
    have e1 : 4 * (A * A) * A = 4 * (A * (A * A)) := by
      rw [Int.mul_assoc, Int.mul_assoc]
    have e2 : 8 * A * A = 8 * (A * A) := Int.mul_assoc 8 A A
    rw [e1, e2]
  have c4 : (2 * A + 2) * (A * A) = 2 * (A * (A * A)) + 2 * (A * A) := by
    rw [Int.add_mul, Int.mul_assoc 2 A (A * A)]
  rw [c2, c3, c4]
  omega

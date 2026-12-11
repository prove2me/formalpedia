-- Prove2me | solution 1 for QuantumChemotaxis.T01_anti_enaqt_amgm_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:58:20.570469+00:00
-- url     : https://prove2.me/submissions/847c13d4-25d3-427e-823f-117463100992

theorem solution (A d y : Int) :
    (A * A + d * d) * (2 * d + y) - 2 * d * (A * A + A * y + d * d) =
    y * ((A - d) * (A - d)) := by
  have e1 : (A * A + d * d) * (2 * d + y) =
      2 * (A * (A * d)) + A * (A * y) + 2 * (d * (d * d)) + d * (d * y) := by
    simp only [Int.add_mul, Int.mul_add]
    have a1 : A * A * (2 * d) = 2 * (A * (A * d)) := by
      rw [Int.mul_comm (A * A) (2 * d), Int.mul_assoc, Int.mul_comm d (A * A), Int.mul_assoc]
    have a2 : A * A * y = A * (A * y) := Int.mul_assoc A A y
    have a3 : d * d * (2 * d) = 2 * (d * (d * d)) := by
      rw [Int.mul_comm (d * d) (2 * d), Int.mul_assoc]
    have a4 : d * d * y = d * (d * y) := Int.mul_assoc d d y
    rw [a1, a2, a3, a4]
    omega
  have e2 : 2 * d * (A * A + A * y + d * d) =
      2 * (A * (A * d)) + 2 * (A * (d * y)) + 2 * (d * (d * d)) := by
    simp only [Int.mul_add]
    have a1 : 2 * d * (A * A) = 2 * (A * (A * d)) := by
      rw [Int.mul_assoc, Int.mul_comm d (A * A), Int.mul_assoc]
    have a2 : 2 * d * (A * y) = 2 * (A * (d * y)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc d A y, Int.mul_comm d A, Int.mul_assoc]
    have a3 : 2 * d * (d * d) = 2 * (d * (d * d)) := Int.mul_assoc 2 d (d * d)
    rw [a1, a2, a3]
  have e3 : y * ((A - d) * (A - d)) =
      A * (A * y) - 2 * (A * (d * y)) + d * (d * y) := by
    have sq0 : (A - d) * (A - d) = A * A - 2 * (A * d) + d * d := by
      simp only [Int.sub_mul, Int.mul_sub]
      have c1 : d * A = A * d := Int.mul_comm d A
      omega
    rw [sq0]
    simp only [Int.mul_add, Int.mul_sub]
    have b1 : y * (A * A) = A * (A * y) := by rw [Int.mul_comm y (A * A), Int.mul_assoc]
    have b2 : y * (2 * (A * d)) = 2 * (A * (d * y)) := by
      rw [Int.mul_comm y (2 * (A * d)), Int.mul_assoc, Int.mul_assoc]
    have b3 : y * (d * d) = d * (d * y) := by rw [Int.mul_comm y (d * d), Int.mul_assoc]
    rw [b1, b2, b3]
  rw [e1, e2, e3]
  omega

-- Prove2me | solution 1 for RectangularKroneckerSharp.universal_pole_gap_cleared
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:57:57.857884+00:00
-- url     : https://prove2.me/submissions/8c735b21-aad2-448a-a33d-37262116f5be

theorem solution (m A B C dimV : Int)
    (hcs : 3 * dimV ≤ m * (A + B + C)) :
    3 * ((m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + B + C - 3))) ≥
    (m - 3) * (3 * (m * m) - (A + B + C)) := by
  have h1 : (m - 3) * (3 * (m * m) - (A + B + C)) =
      3 * (m * (m * m)) - 9 * (m * m) - m * (A + B + C) + 3 * (A + B + C) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : m * (3 * (m * m)) = 3 * (m * (m * m)) := by
      rw [Int.mul_comm m (3 * (m * m)), Int.mul_assoc 3 (m * m) m, Int.mul_comm (m * m) m]
    have e2 : 3 * (3 * (m * m)) = 9 * (m * m) := by rw [← Int.mul_assoc]; rfl
    rw [e1, e2]
    omega
  rw [h1]
  omega

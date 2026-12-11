-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T07_renewal_sum_min_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:01:10.675135+00:00
-- url     : https://prove2.me/submissions/2210e761-a5df-4ae6-bb1b-5eb054a3b80b

theorem solution (x m rc : Int) :
    (1 + rc) * (x * x + rc * (m * m)) - rc * ((x + m) * (x + m)) =
    (x - rc * m) * (x - rc * m) := by
  have sq1 : (x + m) * (x + m) = x * x + 2 * (x * m) + m * m := by
    simp only [Int.add_mul, Int.mul_add]; rw [Int.mul_comm m x]; omega
  have sq2 : (x - rc * m) * (x - rc * m) = x * x - 2 * (rc * (x * m)) + (rc * rc) * (m * m) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have e1 : x * (rc * m) = rc * (x * m) := by rw [← Int.mul_assoc, Int.mul_comm x rc, Int.mul_assoc]
    have e2 : rc * m * x = rc * (x * m) := by rw [Int.mul_assoc, Int.mul_comm m x]
    have e3 : rc * m * (rc * m) = (rc * rc) * (m * m) := by
      rw [Int.mul_assoc, ← Int.mul_assoc m rc m, Int.mul_comm m rc, Int.mul_assoc rc m m, ← Int.mul_assoc rc rc]
    rw [e1, e2, e3]; omega
  rw [sq1, sq2]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul]
  have f1 : rc * (rc * (m * m)) = (rc * rc) * (m * m) := (Int.mul_assoc rc rc (m * m)).symm
  have f2 : rc * (2 * (x * m)) = 2 * (rc * (x * m)) := by rw [← Int.mul_assoc, Int.mul_comm rc 2, Int.mul_assoc]
  rw [f1, f2]; omega

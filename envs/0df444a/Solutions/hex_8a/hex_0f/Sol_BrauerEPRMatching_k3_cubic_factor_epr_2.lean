-- Prove2me | solution 2 for BrauerEPRMatching.k3_cubic_factor_epr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:00:07.16529+00:00
-- url     : https://prove2.me/submissions/016802b9-297c-47a9-ae3f-fb9293a485ed

theorem solution (x : Int) :
    x * x * x - 3 * x - 2 = (x - 2) * ((x + 1) * (x + 1)) := by
  have h1 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  rw [h1, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have h2 : x * (2 * x) = 2 * (x * x) := by rw [Int.mul_comm x (2 * x), Int.mul_assoc]
  have h3 : 2 * (2 * x) = 4 * x := by omega
  have h4 : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
  omega

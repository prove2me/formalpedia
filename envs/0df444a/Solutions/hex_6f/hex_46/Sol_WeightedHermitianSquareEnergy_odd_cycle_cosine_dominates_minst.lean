-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.odd_cycle_cosine_dominates_minst
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:54:15.691178+00:00
-- url     : https://prove2.me/submissions/daf37f42-d618-41c4-9454-39b5cc4336f8

theorem solution (k : Int) (hk : 4 <= k) :
    (k - 1) * (2 * (k * k) - 5) < 2 * k * (k * k - 5) := by
  have hl : (k - 1) * (2 * (k * k) - 5) = 2 * (k * k * k) - 2 * (k * k) - 5 * k + 5 := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
    have c1 : k * (2 * (k * k)) = 2 * (k * k * k) := by
      calc k * (2 * (k * k)) = 2 * (k * (k * k)) := by
            rw [← Int.mul_assoc, Int.mul_comm k 2, Int.mul_assoc]
        _ = 2 * (k * k * k) := by rw [← Int.mul_assoc k k k]
    have c2 : k * 5 = 5 * k := Int.mul_comm k 5
    omega
  have hr : 2 * k * (k * k - 5) = 2 * (k * k * k) - 10 * k := by
    rw [Int.mul_sub]
    have c1 : 2 * k * (k * k) = 2 * (k * k * k) := by
      rw [Int.mul_assoc 2 k (k * k), ← Int.mul_assoc k k k]
    have c2 : 2 * k * 5 = 10 * k := by
      rw [Int.mul_comm (2 * k) 5, ← Int.mul_assoc, Int.mul_comm 5 2]; omega
    omega
  have hq : 4 * k <= k * k := Int.mul_le_mul_of_nonneg_right hk (by omega)
  omega

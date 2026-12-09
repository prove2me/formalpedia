-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.convex_comb_basin2_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:50:29.353972+00:00
-- url     : https://prove2.me/submissions/f59a5121-6c5f-492e-a74b-f26fc3c27b68

theorem solution (n k m : Int) :
    (2 * k - n) * (4 * m * (n * n) - 4 * m * k * n)
      + 2 * (n - k) * (2 * m * (n * n) - 4 * m * k * n + k * k * n)
      = 2 * (k * k) * (n - k) * n := by
  have h1 : (2 * k - n) * (4 * m * (n * n) - 4 * m * k * n) =
      8 * (m * (k * (n * n))) - 8 * (m * (k * (k * n)))
      - 4 * (m * (n * (n * n))) + 4 * (m * (k * (n * n))) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 2 * k * (4 * m * (n * n)) = 8 * (m * (k * (n * n))) := by
      calc 2 * k * (4 * m * (n * n)) = 2 * (k * (4 * (m * (n * n)))) := by
            rw [Int.mul_assoc 2 k _, Int.mul_assoc 4 m _]
        _ = 2 * (4 * (k * (m * (n * n)))) := by
            rw [← Int.mul_assoc k 4 _, Int.mul_comm k 4, Int.mul_assoc 4 k _]
        _ = 8 * (k * (m * (n * n))) := by omega
        _ = 8 * (m * (k * (n * n))) := by
            rw [← Int.mul_assoc k m _, Int.mul_comm k m, Int.mul_assoc m k _]
    have a2 : 2 * k * (4 * m * k * n) = 8 * (m * (k * (k * n))) := by
      calc 2 * k * (4 * m * k * n) = 2 * (k * (4 * (m * (k * n)))) := by
            rw [Int.mul_assoc 2 k _, Int.mul_assoc 4 m k, Int.mul_assoc 4 (m * k) n, Int.mul_assoc m k n]
        _ = 2 * (4 * (k * (m * (k * n)))) := by
            rw [← Int.mul_assoc k 4 _, Int.mul_comm k 4, Int.mul_assoc 4 k _]
        _ = 8 * (k * (m * (k * n))) := by omega
        _ = 8 * (m * (k * (k * n))) := by
            rw [← Int.mul_assoc k m _, Int.mul_comm k m, Int.mul_assoc m k _]
    have a3 : n * (4 * m * (n * n)) = 4 * (m * (n * (n * n))) := by
      calc n * (4 * m * (n * n)) = 4 * m * (n * n) * n := Int.mul_comm _ _
        _ = 4 * m * ((n * n) * n) := Int.mul_assoc (4 * m) (n * n) n
        _ = 4 * (m * ((n * n) * n)) := Int.mul_assoc 4 m _
        _ = 4 * (m * (n * (n * n))) := by rw [Int.mul_comm (n * n) n]
    have a4 : n * (4 * m * k * n) = 4 * (m * (k * (n * n))) := by
      calc n * (4 * m * k * n) = 4 * m * k * n * n := Int.mul_comm _ _
        _ = 4 * (m * (k * (n * n))) := by
            rw [Int.mul_assoc (4 * m * k) n n, Int.mul_assoc (4 * m) k _, Int.mul_assoc 4 m _]
    omega
  have h2 : 2 * (n - k) * (2 * m * (n * n) - 4 * m * k * n + k * k * n) =
      4 * (m * (n * (n * n))) - 8 * (m * (k * (n * n))) + 2 * (k * (k * (n * n)))
      - 4 * (m * (k * (n * n))) + 8 * (m * (k * (k * n))) - 2 * (k * (k * (k * n))) := by
    have hd : 2 * (n - k) = 2 * n - 2 * k := Int.mul_sub 2 n k
    rw [hd, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have b1 : 2 * n * (2 * m * (n * n)) = 4 * (m * (n * (n * n))) := by
      calc 2 * n * (2 * m * (n * n)) = 2 * (n * (2 * (m * (n * n)))) := by
            rw [Int.mul_assoc 2 n _, Int.mul_assoc 2 m _]
        _ = 2 * (2 * (n * (m * (n * n)))) := by
            rw [← Int.mul_assoc n 2 _, Int.mul_comm n 2, Int.mul_assoc 2 n _]
        _ = 4 * (m * (n * (n * n))) := by
            rw [← Int.mul_assoc n m _, Int.mul_comm n m, Int.mul_assoc m n _]; omega
    have b2 : 2 * n * (4 * m * k * n) = 8 * (m * (k * (n * n))) := by
      calc 2 * n * (4 * m * k * n) = 2 * (n * (4 * (m * (k * n)))) := by
            rw [Int.mul_assoc 2 n _, Int.mul_assoc 4 m k, Int.mul_assoc 4 (m * k) n, Int.mul_assoc m k n]
        _ = 2 * (4 * (n * (m * (k * n)))) := by
            rw [← Int.mul_assoc n 4 _, Int.mul_comm n 4, Int.mul_assoc 4 n _]
        _ = 8 * (n * (m * (k * n))) := by omega
        _ = 8 * (m * (k * (n * n))) := by
            rw [← Int.mul_assoc n m _, Int.mul_comm n m, Int.mul_assoc m n _,
                ← Int.mul_assoc n k _, Int.mul_comm n k, Int.mul_assoc k n n]
    have b3 : 2 * n * (k * k * n) = 2 * (k * (k * (n * n))) := by
      calc 2 * n * (k * k * n) = 2 * (n * (k * (k * n))) := by rw [Int.mul_assoc 2 n _, Int.mul_assoc k k n]
        _ = 2 * (k * (k * (n * n))) := by
            rw [← Int.mul_assoc n k _, Int.mul_comm n k, Int.mul_assoc k n _,
                ← Int.mul_assoc n k _, Int.mul_comm n k, Int.mul_assoc k n n]
    have b4 : 2 * k * (2 * m * (n * n)) = 4 * (m * (k * (n * n))) := by
      calc 2 * k * (2 * m * (n * n)) = 2 * (k * (2 * (m * (n * n)))) := by
            rw [Int.mul_assoc 2 k _, Int.mul_assoc 2 m _]
        _ = 2 * (2 * (k * (m * (n * n)))) := by
            rw [← Int.mul_assoc k 2 _, Int.mul_comm k 2, Int.mul_assoc 2 k _]
        _ = 4 * (m * (k * (n * n))) := by
            rw [← Int.mul_assoc k m _, Int.mul_comm k m, Int.mul_assoc m k _]; omega
    have b5 : 2 * k * (4 * m * k * n) = 8 * (m * (k * (k * n))) := by
      calc 2 * k * (4 * m * k * n) = 2 * (k * (4 * (m * (k * n)))) := by
            rw [Int.mul_assoc 2 k _, Int.mul_assoc 4 m k, Int.mul_assoc 4 (m * k) n, Int.mul_assoc m k n]
        _ = 2 * (4 * (k * (m * (k * n)))) := by
            rw [← Int.mul_assoc k 4 _, Int.mul_comm k 4, Int.mul_assoc 4 k _]
        _ = 8 * (m * (k * (k * n))) := by
            rw [← Int.mul_assoc k m _, Int.mul_comm k m, Int.mul_assoc m k _]; omega
    have b6 : 2 * k * (k * k * n) = 2 * (k * (k * (k * n))) := by
      rw [Int.mul_assoc 2 k _, Int.mul_assoc k k n]
    omega
  have hr : 2 * (k * k) * (n - k) * n =
      2 * (k * (k * (n * n))) - 2 * (k * (k * (k * n))) := by
    rw [Int.mul_sub, Int.sub_mul]
    have c1 : 2 * (k * k) * n * n = 2 * (k * (k * (n * n))) := by
      rw [Int.mul_assoc (2 * (k * k)) n n, Int.mul_assoc 2 (k * k) _, Int.mul_assoc k k _]
    have c2 : 2 * (k * k) * k * n = 2 * (k * (k * (k * n))) := by
      rw [Int.mul_assoc (2 * (k * k)) k n, Int.mul_assoc 2 (k * k) _, Int.mul_assoc k k _]
    omega
  omega

-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.quartic_p2_bound_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:52:06.3413+00:00
-- url     : https://prove2.me/submissions/4feb0700-16f0-43e9-b775-6b488539e6ea

theorem solution (n k : Int) :
    27 * (n * n * (n * n)) - 256 * (k * k * k * (n - k)) =
      ((4 * k - 3 * n) * (4 * k - 3 * n)) * (16 * (k * k) + 8 * (k * n) + 3 * (n * n)) := by
  have hl : 256 * (k * k * k * (n - k)) =
      256 * (k * k * (k * n)) - 256 * (k * k * (k * k)) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_assoc (k * k) k n, Int.mul_assoc (k * k) k k]
  have hsq : (4 * k - 3 * n) * (4 * k - 3 * n) = 16 * (k * k) - 24 * (k * n) + 9 * (n * n) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have s1 : 4 * k * (4 * k) = 16 * (k * k) := by
      rw [Int.mul_assoc 4 k _, ← Int.mul_assoc k 4 k, Int.mul_comm k 4, Int.mul_assoc 4 k k]; omega
    have s2 : 4 * k * (3 * n) = 12 * (k * n) := by
      rw [Int.mul_assoc 4 k _, ← Int.mul_assoc k 3 n, Int.mul_comm k 3, Int.mul_assoc 3 k n]; omega
    have s3 : 3 * n * (4 * k) = 12 * (k * n) := by rw [Int.mul_comm (3 * n) (4 * k), s2]
    have s4 : 3 * n * (3 * n) = 9 * (n * n) := by
      rw [Int.mul_assoc 3 n _, ← Int.mul_assoc n 3 n, Int.mul_comm n 3, Int.mul_assoc 3 n n]; omega
    omega
  rw [hsq]
  have hr : (16 * (k * k) - 24 * (k * n) + 9 * (n * n)) *
      (16 * (k * k) + 8 * (k * n) + 3 * (n * n)) =
      256 * (k * k * (k * k)) - 256 * (k * k * (k * n)) + 27 * (n * n * (n * n)) := by
    rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have p1 : 16 * (k * k) * (16 * (k * k)) = 256 * (k * k * (k * k)) := by
      rw [Int.mul_assoc 16 (k * k) _, ← Int.mul_assoc (k * k) 16 _, Int.mul_comm (k * k) 16, Int.mul_assoc 16 (k * k) _]; omega
    have p2 : 16 * (k * k) * (8 * (k * n)) = 128 * (k * k * (k * n)) := by
      rw [Int.mul_assoc 16 (k * k) _, ← Int.mul_assoc (k * k) 8 _, Int.mul_comm (k * k) 8, Int.mul_assoc 8 (k * k) _]; omega
    have p3 : 16 * (k * k) * (3 * (n * n)) = 48 * ((k * k) * (n * n)) := by
      rw [Int.mul_assoc 16 (k * k) _, ← Int.mul_assoc (k * k) 3 _, Int.mul_comm (k * k) 3, Int.mul_assoc 3 (k * k) _]; omega
    have p4 : 24 * (k * n) * (16 * (k * k)) = 384 * (k * k * (k * n)) := by
      rw [Int.mul_assoc 24 (k * n) _, ← Int.mul_assoc (k * n) 16 _, Int.mul_comm (k * n) 16,
          Int.mul_assoc 16 (k * n) _, Int.mul_comm (k * n) (k * k)]; omega
    have p5 : 24 * (k * n) * (8 * (k * n)) = 192 * ((k * k) * (n * n)) := by
      have kn2 : (k * n) * (k * n) = (k * k) * (n * n) := by
        calc (k * n) * (k * n) = k * (n * (k * n)) := Int.mul_assoc k n (k * n)
          _ = k * ((k * n) * n) := by rw [Int.mul_comm n (k * n)]
          _ = k * (k * (n * n)) := by rw [Int.mul_assoc k n n]
          _ = (k * k) * (n * n) := (Int.mul_assoc k k (n * n)).symm
      rw [Int.mul_assoc 24 (k * n) _, ← Int.mul_assoc (k * n) 8 _, Int.mul_comm (k * n) 8,
          Int.mul_assoc 8 (k * n) _, kn2]; omega
    have p6 : 24 * (k * n) * (3 * (n * n)) = 72 * ((k * n) * (n * n)) := by
      rw [Int.mul_assoc 24 (k * n) _, ← Int.mul_assoc (k * n) 3 _, Int.mul_comm (k * n) 3, Int.mul_assoc 3 (k * n) _]; omega
    have p7 : 9 * (n * n) * (16 * (k * k)) = 144 * ((k * k) * (n * n)) := by
      rw [Int.mul_assoc 9 (n * n) _, ← Int.mul_assoc (n * n) 16 _, Int.mul_comm (n * n) 16,
          Int.mul_assoc 16 (n * n) _, Int.mul_comm (n * n) (k * k)]; omega
    have p8 : 9 * (n * n) * (8 * (k * n)) = 72 * ((k * n) * (n * n)) := by
      rw [Int.mul_assoc 9 (n * n) _, ← Int.mul_assoc (n * n) 8 _, Int.mul_comm (n * n) 8,
          Int.mul_assoc 8 (n * n) _, Int.mul_comm (n * n) (k * n)]; omega
    have p9 : 9 * (n * n) * (3 * (n * n)) = 27 * (n * n * (n * n)) := by
      rw [Int.mul_assoc 9 (n * n) _, ← Int.mul_assoc (n * n) 3 _, Int.mul_comm (n * n) 3, Int.mul_assoc 3 (n * n) _]; omega
    omega
  omega

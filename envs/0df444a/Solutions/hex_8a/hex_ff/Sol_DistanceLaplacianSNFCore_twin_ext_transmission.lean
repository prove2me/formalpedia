-- Prove2me | solution 1 for DistanceLaplacianSNFCore.twin_ext_transmission
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:50:30.20048+00:00
-- url     : https://prove2.me/submissions/df9b525a-4644-489f-a547-16f87c72275a

theorem solution (m c t : Nat) (hm : 1 <= m) (ht : (m - 1) * c <= t) :
    (t + c) - m * c = t - (m - 1) * c := by
  have hmc : m * c = (m - 1) * c + c := by
    have h1 : m = (m - 1) + 1 := by omega
    conv => lhs; rw [h1]
    rw [Nat.add_mul, Nat.one_mul]
  omega

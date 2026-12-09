-- Prove2me | solution 1 for SignedLaplacianSNFCore.subdiv_vertex_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:18:45.93226+00:00
-- url     : https://prove2.me/submissions/9458b82b-8eb6-4222-b7ad-5ca9dbfdb6d4

theorem solution (n m k : Nat) (hk : 2 <= k) :
    n + (k - 1) * m = (k - 2) * m + (m + n) := by
  have h1 : k - 1 = (k - 2) + 1 := by omega
  rw [h1, Nat.add_mul, Nat.one_mul]
  omega

-- Prove2me | solution 1 for UnitaryCayleySNFCore.t15_eig_pq_top_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:00:43.625746+00:00
-- url     : https://prove2.me/submissions/386816c3-248b-459e-bc09-da118ab68066

theorem solution (a b : Nat) :
    a * b + 2 * (a + b) + 3 = (a + 1) * (b + 1) + (a + 1) + (b + 1) := by
  have h1 : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    calc (a + 1) * (b + 1) = (a + 1) * b + (a + 1) * 1 := Nat.mul_add (a + 1) b 1
      _ = (a * b + 1 * b) + (a + 1) := by rw [Nat.add_mul, Nat.mul_one]
      _ = a * b + a + b + 1 := by omega
  omega

-- Prove2me | solution 1 for LineGraphCore.triangular_odd_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:43:40.090662+00:00
-- url     : https://prove2.me/submissions/4b226e5f-5732-4b0a-8add-25e7c66f56c1

theorem solution (n : Nat) :
    2 * (n - 4) ∣ 2 * (n - 2) * (n - 4) := by
  refine ⟨n - 2, ?_⟩
  rw [Nat.mul_assoc 2 (n - 4) (n - 2), Nat.mul_comm (n - 4) (n - 2), ← Nat.mul_assoc]

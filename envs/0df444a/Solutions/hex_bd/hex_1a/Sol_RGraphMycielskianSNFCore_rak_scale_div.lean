-- Prove2me | solution 1 for RGraphMycielskianSNFCore.rak_scale_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:47:13.263503+00:00
-- url     : https://prove2.me/submissions/4e3c27c9-a0aa-43d6-9283-7c99e67843a6

theorem solution (p q g1 g2 : Nat) (h : g1 ∣ g2) :
    (p * q * g1) ∣ (p * q * g2) := by
  rcases h with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [ht, ← Nat.mul_assoc]

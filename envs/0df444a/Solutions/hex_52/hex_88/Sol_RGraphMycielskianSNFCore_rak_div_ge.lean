-- Prove2me | solution 1 for RGraphMycielskianSNFCore.rak_div_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:46:52.675563+00:00
-- url     : https://prove2.me/submissions/cf3a72ea-7e26-46bd-84c5-66681907c67e

theorem solution (p q s : Nat) :
    q ∣ p * q * s := by
  refine ⟨p * s, ?_⟩
  calc
    p * q * s = (q * p) * s := by rw [Nat.mul_comm p q]
    _ = q * (p * s) := Nat.mul_assoc q p s

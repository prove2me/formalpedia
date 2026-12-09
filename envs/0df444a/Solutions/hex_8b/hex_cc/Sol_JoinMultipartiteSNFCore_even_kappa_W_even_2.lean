-- Prove2me | solution 2 for JoinMultipartiteSNFCore.even_kappa_W_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:16:17.548554+00:00
-- url     : https://prove2.me/submissions/374fdbb1-fef5-4ff6-b41c-4cc19f94f040

theorem solution (q P Q : Nat) :
    2 ∣ (2 * q * P + 2 * Q) := by
  exact ⟨q * P + Q, by rw [Nat.mul_add, Nat.mul_assoc]⟩

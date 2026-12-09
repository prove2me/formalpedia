-- Prove2me | solution 1 for JoinMultipartiteSNFCore.even_kappa_W_even
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:13:39.886331+00:00
-- url     : https://prove2.me/submissions/fa62491e-219e-4a38-be45-30cc1425deb9


theorem solution (q P Q : Nat) :
    2 ∣ (2 * q * P + 2 * Q) := by
  exact ⟨q * P + Q, by rw [Nat.mul_add, Nat.mul_assoc]⟩
#print axioms solution

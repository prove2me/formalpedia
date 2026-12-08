-- Prove2me | solution 1 for SignedGraphDnSNFCore.neg_star_even_div_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:54:19.733271+00:00
-- url     : https://prove2.me/submissions/c25dd408-5718-4454-922c-144b19a6a15c

theorem solution (q r : Nat) :
    (2 ∣ 2 * q) ∧ (2 * q ∣ r * (2 * q - 1 - r) * (2 * q)) :=
  ⟨⟨q, rfl⟩, ⟨r * (2 * q - 1 - r), Nat.mul_comm (r * (2 * q - 1 - r)) (2 * q)⟩⟩

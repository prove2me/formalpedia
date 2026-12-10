-- Prove2me | solution 1 for TransitiveTournamentPGST.pgstOrder_pow2_mul_prime_all_pairs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:23:26.232952+00:00
-- url     : https://prove2.me/submissions/b14dc9f5-e2f1-44dd-a843-b7ede163957b

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (a p : Nat)
    (hcong : 2 ^ (a + 1) ∣ (p - 1)) :
    pgstOrderFromOddPrimes (2 ^ a * p) [p] = 2 ^ a * p := by
  unfold pgstOrderFromOddPrimes
  simp only [List.map, listGcd, Nat.gcd_zero_right]
  apply Nat.gcd_eq_left
  rcases hcong with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.mul_assoc] at hk
  have hhalf : (p - 1) / 2 = 2 ^ a * k := by
    rw [hk]
    simp
  have hdiv : p * (p - 1) / 2 = p * ((p - 1) / 2) := by
    have hev : 2 ∣ (p - 1) := by omega
    rcases hev with ⟨m, hm⟩
    rw [hm]
    have h1 : p * (2 * m) = 2 * (p * m) := by
      rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
    rw [h1]
    simp
  rw [hdiv, hhalf]
  calc p * (2 ^ a * k) = (p * 2 ^ a) * k := (Nat.mul_assoc _ _ _).symm
  _ = (2 ^ a * p) * k := by rw [Nat.mul_comm p (2 ^ a)]

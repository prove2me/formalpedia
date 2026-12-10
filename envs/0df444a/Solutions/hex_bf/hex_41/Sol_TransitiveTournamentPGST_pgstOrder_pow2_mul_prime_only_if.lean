-- Prove2me | solution 1 for TransitiveTournamentPGST.pgstOrder_pow2_mul_prime_only_if
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:23:42.9844+00:00
-- url     : https://prove2.me/submissions/33a95e77-1440-47d3-a2b3-7454e1b64b16

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (a p : Nat) (hp : p % 2 = 1)
    (hall : pgstOrderFromOddPrimes (2 ^ a * p) [p] = 2 ^ a * p) :
    2 ^ (a + 1) ∣ (p - 1) := by
  unfold pgstOrderFromOddPrimes at hall
  simp only [List.map, listGcd, Nat.gcd_zero_right] at hall
  have hdvd : (2 ^ a * p) ∣ (p * (p - 1) / 2) := by
    rw [← hall]
    exact Nat.gcd_dvd_right _ _
  have hdiv : p * (p - 1) / 2 = p * ((p - 1) / 2) := by
    have hev : 2 ∣ (p - 1) := by omega
    rcases hev with ⟨m, hm⟩
    rw [hm]
    have h1 : p * (2 * m) = 2 * (p * m) := by
      rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
    rw [h1]
    simp
  rw [hdiv] at hdvd
  rcases hdvd with ⟨k, hk⟩
  have hp_pos : 0 < p := by omega
  have hcancel : (p - 1) / 2 = 2 ^ a * k := by
    have h1 : p * ((p - 1) / 2) = p * (2 ^ a * k) := by
      calc p * ((p - 1) / 2) = 2 ^ a * p * k := hk
      _ = (p * 2 ^ a) * k := by rw [Nat.mul_comm (2 ^ a) p]
      _ = p * (2 ^ a * k) := Nat.mul_assoc _ _ _
    exact Nat.eq_of_mul_eq_mul_left hp_pos h1
  refine ⟨k, ?_⟩
  have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.mul_assoc, ← hcancel]
  omega

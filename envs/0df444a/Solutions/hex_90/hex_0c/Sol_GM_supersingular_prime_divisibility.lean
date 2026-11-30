-- Prove2me | solution 1 for GM.supersingular_prime_divisibility
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-30T08:24:19.027443+00:00
-- url     : https://prove2.me/submissions/f05ca4b2-bb60-471b-b240-43693991b5dd

import Mathlib
import Definitions.hex_ec.hex_a5.Def_GM

theorem solution (p : ℕ) (hp : Nat.Prime p) :
    p ∣ GM.monsterOrder ↔ p ∈ GM.supersingularPrimes := by
  have dvdPrime {q : ℕ} (hq : Nat.Prime q) : p ∣ q ↔ p = q :=
    Nat.dvd_prime_two_le hq hp.two_le
  have dvdPow {q k : ℕ} (hk : k ≠ 0) : p ∣ q ^ k ↔ p ∣ q :=
    hp.prime.dvd_pow_iff_dvd hk
  simp (disch := norm_num) only [GM.monsterOrder, GM.supersingularPrimes,
    hp.dvd_mul, dvdPow, dvdPrime, List.mem_cons, List.not_mem_nil, or_false, or_assoc]

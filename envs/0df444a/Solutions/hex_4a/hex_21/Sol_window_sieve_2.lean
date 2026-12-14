-- Prove2me | solution 2 for window_sieve
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:21:32.225827+00:00
-- url     : https://prove2.me/submissions/02afb917-c36c-455b-87ac-873c310ea0a6

import Mathlib
import Definitions.hex_0d.hex_9e.Def_Paper_Defs_Defs
namespace LastDigitPaper
end LastDigitPaper
namespace PrimeEndings
end PrimeEndings
namespace UniversalVanishing
end UniversalVanishing
namespace ZeroCriteria
end ZeroCriteria
namespace analyticOrderAt
end analyticOrderAt
namespace prime_mod30
end prime_mod30
namespace primesSpec
end primesSpec
namespace LastDigitPaper.Contour
end LastDigitPaper.Contour
namespace LastDigitPaper.Moments
end LastDigitPaper.Moments
namespace LastDigitPaper.Series
end LastDigitPaper.Series
namespace LastDigitPaper.Zeta
end LastDigitPaper.Zeta
namespace PrimeEndings.Digits
end PrimeEndings.Digits
namespace PrimeEndings.Wheel30
end PrimeEndings.Wheel30
namespace PrimeEndings.ZetaBridge
end PrimeEndings.ZetaBridge
namespace UniversalVanishing.ContourBounds
end UniversalVanishing.ContourBounds
namespace UniversalVanishing.ExplicitFormula
end UniversalVanishing.ExplicitFormula
namespace UniversalVanishing.Normalization
end UniversalVanishing.Normalization
namespace UniversalVanishing.PrimeConnections
end UniversalVanishing.PrimeConnections
namespace ZeroCriteria.onCriticalLine_of_riemannHypothesis
end ZeroCriteria.onCriticalLine_of_riemannHypothesis
namespace LastDigitPaper.Contour.ClosedRectangle
end LastDigitPaper.Contour.ClosedRectangle
namespace LastDigitPaper.Contour.IsSievePrime
end LastDigitPaper.Contour.IsSievePrime
namespace LastDigitPaper.Contour.OpenRectangle
end LastDigitPaper.Contour.OpenRectangle
namespace LastDigitPaper.Contour.correctionPoint
end LastDigitPaper.Contour.correctionPoint
namespace LastDigitPaper.Contour.twoPiIInv
end LastDigitPaper.Contour.twoPiIInv
namespace LastDigitPaper.Moments.Admissibility
end LastDigitPaper.Moments.Admissibility
namespace LastDigitPaper.Moments.D40Continuation
end LastDigitPaper.Moments.D40Continuation
namespace LastDigitPaper.Moments.auxiliary
end LastDigitPaper.Moments.auxiliary
namespace LastDigitPaper.Moments.auxiliaryCorrectionIndices
end LastDigitPaper.Moments.auxiliaryCorrectionIndices
namespace LastDigitPaper.Moments.factor
end LastDigitPaper.Moments.factor
namespace LastDigitPaper.Moments.finiteD40
end LastDigitPaper.Moments.finiteD40
namespace LastDigitPaper.Moments.principalPoles
end LastDigitPaper.Moments.principalPoles
namespace LastDigitPaper.Moments.residuePoles
end LastDigitPaper.Moments.residuePoles
namespace LastDigitPaper.Series.copLambda
end LastDigitPaper.Series.copLambda
namespace LastDigitPaper.Series.residueD
end LastDigitPaper.Series.residueD
namespace LastDigitPaper.Series.zetaLocal
end LastDigitPaper.Series.zetaLocal
namespace PrimeEndings.Wheel30.survives
end PrimeEndings.Wheel30.survives
namespace UniversalVanishing.ExplicitFormula.normalizedPsi
end UniversalVanishing.ExplicitFormula.normalizedPsi
namespace UniversalVanishing.ExplicitFormula.zeroTerm
end UniversalVanishing.ExplicitFormula.zeroTerm
namespace UniversalVanishing.PrimeConnections.coprimePsi
end UniversalVanishing.PrimeConnections.coprimePsi
namespace UniversalVanishing.PrimeConnections.psiSelect
end UniversalVanishing.PrimeConnections.psiSelect
namespace UniversalVanishing.PrimeConnections.residuePsi
end UniversalVanishing.PrimeConnections.residuePsi
namespace UniversalVanishing.PrimeConnections.truncatedD10
end UniversalVanishing.PrimeConnections.truncatedD10
namespace UniversalVanishing.PrimeConnections.truncatedResidueD
end UniversalVanishing.PrimeConnections.truncatedResidueD
namespace LastDigitPaper.Moments.Admissibility.correctionIndexSet
end LastDigitPaper.Moments.Admissibility.correctionIndexSet
namespace LastDigitPaper.Moments.Admissibility.correctionIndices
end LastDigitPaper.Moments.Admissibility.correctionIndices

open PrimeEndings

/-!
# Primes in the residue classes 1, 3, 7, 9 (mod 10)

Main results:
* `prime_ending`: every prime `p > 5` satisfies `p % 10 ∈ {1, 3, 7, 9}`.
* `prime_mod30`: every prime `p > 5` is coprime to 30 (the mod-30 wheel loses no prime).
* `removed_not_prime`: no `n > 5` with `n % 10 ∈ {0, 2, 4, 5, 6, 8}` is prime.
* `smallest_factor_le_sqrt`: a composite `n` has `minFac n ^ 2 ≤ n`, so sieving by primes up to
  `√x` suffices.
* `survives_iff`, `mem_primesSpec`: the sieve rule on the 40% keeps exactly the primes above 5,
  and the reference sieve `primesSpec x` lists exactly the primes up to `x`.
* `survivor_count`: for every `x ≥ 5`, the survivors of the sieve on the 40% plus 2, 3, 5 number
  exactly `π(x)`; `prime_count_100`, `prime_count_1000`: Lean's kernel runs the method and obtains
  `π(100) = 25` and `π(1000) = 168`.
* `infinitely_many_ending`: infinitely many primes end in each of 1, 3, 7 and 9 (Dirichlet).
* `sqrt_rule`, `square_not_prime`, `square_needs_p`: sieving by the primes up to `√x` is enough,
  and each prime is needed from its square on.
* `three_seven_enough`, `three_seven_fails_at_121`: on the 40%, 3 and 7 alone leave exactly the
  primes up to 120, and first fail at 121 = 11 × 11.
* `mul_coprime_ten`, `multiplier_range`, `window_sieve`: the sieve on any window `[a, b]`,
  started at `max p ⌈a/p⌉` for each sieving prime, keeps exactly the primes in `[max a 6, b]`.
* `known_primes_reach`, `bootstrap`, `known_primes_not_enough`: the primes up to `Y` decide every
  number up to `Y²`, so the sieve finds each prime before it needs it; but no fixed, finite list
  of primes is enough forever.
* `prime_alive`, `next_pickup_prime`, `stop_rule`: the sieve as a pick-up loop. The smallest number
  still standing above the last prime picked up is always the next prime (only 5 is skipped), no
  prime is ever removed, and once `p * p > x` everything still standing up to `x` is prime.

Computation: `report a b g` lists the primes in `[a, b]` together with summary statistics.
Windows with `√b ≤ 2·10⁶` are sieved exactly. Larger windows are pre-sieved by all primes up to
`2·10⁶` and the survivors are tested with Miller-Rabin on the first 20 prime bases; this is
deterministic for `n < ψ₁₃ = 3,317,044,064,679,887,385,961,981` (Sorenson and Webster,
Math. Comp. 2017) and probabilistic above it.
-/

/-! ## Theorems -/













/-! ## Sieve correctness -/











/-! ## The method counts the primes exactly -/



/-! ## Exact prime counts, computed by Lean's kernel through the method

`survivor_count` turns a count of survivors into a value of `π(x)`. Lean's kernel performs the
counts below itself, using `SurvivesBelow`, the same survival rule with divisors tested only below
a bound `B` (equivalent to `Survives` for `n < B * B`, by `survivesBelow_iff`). -/














/-! ## Step 11: the square-root rule, and the sieve with 3 and 7 -/



















/-! ## The sieve on an arbitrary window `[a, b]` -/

/-- Lemma 1: for `p` coprime to 10, `p * k` is coprime to 10 exactly when `k` is. -/
theorem mul_coprime_ten {p k : ℕ} (hp : Nat.Coprime p 10) :
    Nat.Coprime (p * k) 10 ↔ Nat.Coprime k 10 := by
  rw [Nat.Coprime, Nat.Coprime, Nat.Coprime.gcd_mul_left_cancel k hp]

/-- The multiplier range of Definition 3: `max p ⌈a/p⌉ ≤ k ≤ ⌊b/p⌋` says exactly that
    `p ≤ k` and `a ≤ p * k ≤ b`. -/
theorem multiplier_range {a b p k : ℕ} (hp : 0 < p) :
    (max p ((a + p - 1) / p) ≤ k ∧ k ≤ b / p) ↔ (p ≤ k ∧ a ≤ p * k ∧ p * k ≤ b) := by
  rw [max_le_iff, Nat.div_le_iff_le_mul_add_pred hp, Nat.le_div_iff_mul_le hp]
  rw [show k * p = p * k from mul_comm k p]
  generalize p * k = m
  omega





/-! ## How far the primes we already know can reach -/







/-! ## The pick-up loop

The sieve as a loop: start with the kept numbers (above 5, ending in 1, 3, 7, 9); pick up a prime
`p`, remove `p * p` and then `p * k` for every larger `k` ending in 1, 3, 7, 9; the next prime to
pick up is the smallest number still standing above `p`; stop when `p * p > x`. -/























/-! ## Candidate set -/

-- The candidate predicate and closed-form count are in `Paper.Defs`.













/-!
## Claim-specific forced-digit and survival interfaces
-/

namespace PrimeEndings

open Digits























































end PrimeEndings


open PrimeEndings

/-!
# Primes in the residue classes 1, 3, 7, 9 (mod 10)

Main results:
* `prime_ending`: every prime `p > 5` satisfies `p % 10 ∈ {1, 3, 7, 9}`.
* `prime_mod30`: every prime `p > 5` is coprime to 30 (the mod-30 wheel loses no prime).
* `removed_not_prime`: no `n > 5` with `n % 10 ∈ {0, 2, 4, 5, 6, 8}` is prime.
* `smallest_factor_le_sqrt`: a composite `n` has `minFac n ^ 2 ≤ n`, so sieving by primes up to
  `√x` suffices.
* `survives_iff`, `mem_primesSpec`: the sieve rule on the 40% keeps exactly the primes above 5,
  and the reference sieve `primesSpec x` lists exactly the primes up to `x`.
* `survivor_count`: for every `x ≥ 5`, the survivors of the sieve on the 40% plus 2, 3, 5 number
  exactly `π(x)`; `prime_count_100`, `prime_count_1000`: Lean's kernel runs the method and obtains
  `π(100) = 25` and `π(1000) = 168`.
* `infinitely_many_ending`: infinitely many primes end in each of 1, 3, 7 and 9 (Dirichlet).
* `sqrt_rule`, `square_not_prime`, `square_needs_p`: sieving by the primes up to `√x` is enough,
  and each prime is needed from its square on.
* `three_seven_enough`, `three_seven_fails_at_121`: on the 40%, 3 and 7 alone leave exactly the
  primes up to 120, and first fail at 121 = 11 × 11.
* `mul_coprime_ten`, `multiplier_range`, `window_sieve`: the sieve on any window `[a, b]`,
  started at `max p ⌈a/p⌉` for each sieving prime, keeps exactly the primes in `[max a 6, b]`.
* `known_primes_reach`, `bootstrap`, `known_primes_not_enough`: the primes up to `Y` decide every
  number up to `Y²`, so the sieve finds each prime before it needs it; but no fixed, finite list
  of primes is enough forever.
* `prime_alive`, `next_pickup_prime`, `stop_rule`: the sieve as a pick-up loop. The smallest number
  still standing above the last prime picked up is always the next prime (only 5 is skipped), no
  prime is ever removed, and once `p * p > x` everything still standing up to `x` is prime.

Computation: `report a b g` lists the primes in `[a, b]` together with summary statistics.
Windows with `√b ≤ 2·10⁶` are sieved exactly. Larger windows are pre-sieved by all primes up to
`2·10⁶` and the survivors are tested with Miller-Rabin on the first 20 prime bases; this is
deterministic for `n < ψ₁₃ = 3,317,044,064,679,887,385,961,981` (Sorenson and Webster,
Math. Comp. 2017) and probabilistic above it.
-/

/-! ## Theorems -/













/-! ## Sieve correctness -/











/-! ## The method counts the primes exactly -/



/-! ## Exact prime counts, computed by Lean's kernel through the method

`survivor_count` turns a count of survivors into a value of `π(x)`. Lean's kernel performs the
counts below itself, using `SurvivesBelow`, the same survival rule with divisors tested only below
a bound `B` (equivalent to `Survives` for `n < B * B`, by `survivesBelow_iff`). -/














/-! ## Step 11: the square-root rule, and the sieve with 3 and 7 -/



















/-! ## The sieve on an arbitrary window `[a, b]` -/









theorem solution (a b n : ℕ) :
    (a ≤ n ∧ n ≤ b ∧ 5 < n ∧ Nat.Coprime n 10 ∧ ¬ CrossedOut a b n) ↔
      (n.Prime ∧ max a 6 ≤ n ∧ n ≤ b) := by
  constructor
  · rintro ⟨ha, hb, h5, hc, hno⟩
    refine ⟨?_, max_le ha (by omega), hb⟩
    by_contra hnp
    set q := n.minFac with hq
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    obtain ⟨k, hk⟩ : q ∣ n := Nat.minFac_dvd n
    have hq2 : q ≠ 2 := by
      intro h; rw [h] at hk; have := Nat.Coprime.coprime_dvd_left (Dvd.intro k hk.symm) hc
      norm_num at this
    have hq5 : q ≠ 5 := by
      intro h; rw [h] at hk; have := Nat.Coprime.coprime_dvd_left (Dvd.intro k hk.symm) hc
      norm_num at this
    have hq3 : 3 ≤ q := by have := hqp.two_le; omega
    have hkq : q ≤ k := by
      have hk1 : k ≠ 1 := by intro h; rw [h, mul_one] at hk; exact hnp (hk ▸ hqp)
      have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
      have := Nat.minFac_le_of_dvd (Nat.minFac_prime hk1).two_le
        ((Nat.minFac_dvd k).trans (Dvd.intro_left q hk.symm))
      exact this.trans (Nat.minFac_le (by omega))
    have hqpos : 0 < q := hqp.pos
    have hkc : Nat.Coprime k 10 := (mul_coprime_ten
      (Nat.Coprime.coprime_dvd_left (Dvd.intro k hk.symm) hc)).1 (hk ▸ hc)
    have hr := (multiplier_range (a := a) (b := b) (k := k) hqpos).2
      ⟨hkq, by omega, by omega⟩
    exact hno ⟨q, k, hqp, hq3, hq5, by nlinarith, hkc, hr.1, hr.2, hk.symm⟩
  · rintro ⟨hp, hmax, hb⟩
    have ha : a ≤ n := le_of_max_le_left hmax
    have h5 : 5 < n := by have := le_of_max_le_right hmax; omega
    refine ⟨ha, hb, h5, ?_, ?_⟩
    · exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
        rcases (Nat.Prime.dvd_mul hp).mp (show n ∣ 2 * 5 from h) with h' | h' <;>
          · have := Nat.le_of_dvd (by norm_num) h'; omega
    · rintro ⟨p, k, hpp, hp3, -, -, -, hr, hk1, hpk⟩
      have hpk' := ((multiplier_range hpp.pos).1 ⟨hr, hk1⟩).1
      rcases hp.eq_one_or_self_of_dvd p (Dvd.intro k hpk) with h | h
      · omega
      · rw [h] at hpk'; have := hp.pos; nlinarith

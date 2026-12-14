-- Prove2me | solution 2 for PrimeEndings.R21_no_fixed_list
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:28:57.273924+00:00
-- url     : https://prove2.me/submissions/0b671818-7585-4b19-bfb1-147333a2b4e1

import Mathlib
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



/-- **The square-root rule, part 2 (nothing less works).** `p * p` is never prime ... -/
theorem square_not_prime (p : ℕ) (hp : p.Prime) : ¬ (p * p).Prime := by
  intro h
  rcases h.eq_one_or_self_of_dvd p (Dvd.intro p rfl) with h1 | h1
  · exact hp.one_lt.ne' h1
  · have := hp.one_lt
    nlinarith

/-- ... and the only prime dividing `p * p` is `p`. So if `p` is left out of the sieve,
    `p * p` survives: every prime is needed from its square on. -/
theorem square_needs_p (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : q ∣ p * p) : q = p := by
  have h1 : q ∣ p := by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1 <;> exact h1
  rcases hp.eq_one_or_self_of_dvd q h1 with h2 | h2
  · exact absurd h2 hq.one_lt.ne'
  · exact h2













/-! ## The sieve on an arbitrary window `[a, b]` -/









/-! ## How far the primes we already know can reach -/





/-- **No finite list of primes is enough forever.** Whatever `Y` is, some non-prime above 1 is
    divisible by no prime up to `Y`: the square of the first prime above `Y`. So the primes known
    at any moment can never cross out all the non-primes still to come. -/
theorem known_primes_not_enough (Y : ℕ) :
    ∃ n, 1 < n ∧ ¬ n.Prime ∧ ∀ p, p.Prime → p ≤ Y → ¬ p ∣ n := by
  obtain ⟨q, hqY, hq⟩ := Nat.exists_infinite_primes (Y + 1)
  refine ⟨q * q, by nlinarith [hq.one_lt], square_not_prime q hq, fun p hp hpY hdvd => ?_⟩
  have := square_needs_p q p hq hp hdvd
  omega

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


open Digits





































open PrimeEndings


theorem solution (Y : ℕ) :
    ∃ n, 1 < n ∧ ¬ n.Prime ∧ ∀ p, p.Prime → p ≤ Y → ¬ p ∣ n :=
  known_primes_not_enough Y

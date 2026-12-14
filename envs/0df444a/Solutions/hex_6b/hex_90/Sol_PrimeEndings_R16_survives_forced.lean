-- Prove2me | solution 1 for PrimeEndings.R16_survives_forced
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T17:08:09.225327+00:00
-- url     : https://prove2.me/submissions/1b0d2370-960e-4f7b-acb8-a0368b0c7c20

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

theorem pe_h_cop10 (n : ℕ) : Nat.Coprime n 10 ↔ ¬ 2 ∣ n ∧ ¬ 5 ∣ n := by
  constructor
  · intro h
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · exact absurd (Nat.Coprime.coprime_dvd_left h2 h) (by decide)
    · exact absurd (Nat.Coprime.coprime_dvd_left h5 h) (by decide)
  · rintro ⟨h2, h5⟩
    have a : Nat.Coprime n 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
    have b : Nat.Coprime n 5 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5).symm
    show Nat.Coprime n (2 * 5)
    exact Nat.Coprime.mul_right a b

theorem pe_h_fourth {p : ℕ} (hp : Nat.Coprime p 10) : p ^ 4 % 10 = 1 := by
  have h := (pe_h_cop10 p).mp hp
  have hr : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
  rw [Nat.pow_mod]
  rcases hr with hr | hr | hr | hr <;> rw [hr] <;> norm_num

theorem pe_h_cof4 {p : ℕ} (hp : Nat.Coprime p 10) (k : ℕ) :
    k % 10 = (p * k % 10) * p ^ 3 % 10 := by
  have h4 := pe_h_fourth hp
  calc k % 10 = (p ^ 4 * k) % 10 := by rw [Nat.mul_mod, h4, one_mul, Nat.mod_mod]
    _ = (p * k * p ^ 3) % 10 := by congr 1; ring
    _ = (p * k % 10) * p ^ 3 % 10 := by rw [Nat.mod_mul_mod]

theorem pe_h_cofactor {p n k : ℕ} (hc : Nat.Coprime n 10) (hn : p * k = n) :
    k % 10 = (n % 10) * p ^ 3 % 10 := by
  have hpc : Nat.Coprime p 10 := Nat.Coprime.coprime_dvd_left ⟨k, hn.symm⟩ hc
  rw [← hn]
  exact pe_h_cof4 hpc k

theorem pe_h_forced (n : ℕ) : (n.Prime ∧ 5 < n) ↔ 5 < n ∧ Nat.Coprime n 10 ∧
      ∀ p k, p.Prime → p * p ≤ n → k % 10 = (n % 10) * p ^ 3 % 10 → p * k ≠ n := by
  constructor
  · rintro ⟨hp, h5⟩
    refine ⟨h5, ?_, ?_⟩
    · rw [pe_h_cop10]
      exact ⟨fun h => by rcases hp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega,
             fun h => by rcases hp.eq_one_or_self_of_dvd 5 h with h' | h' <;> omega⟩
    · intro q k hq hqq _ hqk
      rcases hp.eq_one_or_self_of_dvd q ⟨k, hqk.symm⟩ with h' | h'
      · exact hq.one_lt.ne' h'
      · rw [h'] at hqq
        have := Nat.mul_le_mul (le_refl n) (show 2 ≤ n by omega)
        omega
  · rintro ⟨h5, hc, h⟩
    refine ⟨?_, h5⟩
    by_contra hnp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    rw [pow_two] at hsq
    obtain ⟨k, hk⟩ := Nat.minFac_dvd n
    exact h n.minFac k hm hsq (pe_h_cofactor hc hk.symm) hk.symm

theorem pe_h_surv (n : ℕ) : PrimeEndings.Survives n ↔ n.Prime ∧ 5 < n := by
  unfold PrimeEndings.Survives
  constructor
  · rintro ⟨h5, _, h⟩
    refine ⟨?_, h5⟩
    by_contra hnp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    rw [pow_two] at hsq
    have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
    exact h n.minFac (by omega) hsq (Nat.minFac_dvd n) hm
  · rintro ⟨hp, h5⟩
    refine ⟨h5, ?_, ?_⟩
    · have h2 : ¬ 2 ∣ n := fun h => by rcases hp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega
      have h5' : ¬ 5 ∣ n := fun h => by rcases hp.eq_one_or_self_of_dvd 5 h with h' | h' <;> omega
      omega
    · intro p _ hpp hpn hpp'
      rcases hp.eq_one_or_self_of_dvd p hpn with h' | h'
      · exact hpp'.one_lt.ne' h'
      · rw [h'] at hpp
        have := Nat.mul_le_mul (le_refl n) (show 2 ≤ n by omega)
        omega


theorem solution (n : ℕ) :
    Survives n ↔ 5 < n ∧ Nat.Coprime n 10 ∧
      ∀ p k, p.Prime → p * p ≤ n → k % 10 = (n % 10) * p ^ 3 % 10 → p * k ≠ n := by
  rw [pe_h_surv]
  exact pe_h_forced n

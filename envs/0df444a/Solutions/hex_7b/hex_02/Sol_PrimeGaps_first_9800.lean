-- Prove2me | solution 1 for PrimeGaps.first_9800
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:52:53.33318+00:00
-- url     : https://prove2.me/submissions/5c168239-6528-457f-92d3-65a9671bc292

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
import Theorems.hex_b2.hex_18.Thm_PrimeGaps_density_transfer
import Theorems.hex_6f.hex_e5.Thm_PrimeGaps_meets_of_DHL

set_option autoImplicit false
section
/-! The analytic input is *a parameter*. It is the common-leading-coefficient
statement for admissible linear forms, not merely a bounded-gap assertion
for translates of a tuple. The conclusion uses actual consecutive primes. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {k : ℕ}





















private theorem prime_gap_bounds (hL : DHL 50) {q r : ℕ} (ht : Threshold q r) :
    DeltaStar r (scaled PreGap q) ∧
    (∀ N, N / (r-1) ≤ (window (scaled PreGap q) 0 N).card) ∧
    UniformBound (scaled PreGap q) (r-1) :=
  density_transfer (meets_of_DHL hL) ht

end PrimeGaps
end

section
/-! Explicit witness tuples. The numerical certificates below use kernel
reduction, not a native decision oracle. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {q a k L : ℕ}









set_option maxRecDepth 8192
set_option maxHeartbeats 6000000



























private theorem many_multiples (sieve : DHL 50) (j : ℕ) :
    j ≤ (window (scaled PreGap 6) 0 (98*j)).card := by
  have h := (prime_gap_bounds sieve (q:=6) (r:=99) (by unfold Threshold; decide)).2.1 (98*j)
  change 98*j / 98 ≤ _ at h
  omega

end PrimeGaps
end

section
/-! Public entry point. All cited results from analytic number theory enter
as explicit hypotheses in theorem statements. -/
namespace PrimeGaps





/-- The example of the first 9,800 multiples of 6 is a finite-count
conclusion, with each membership meaning unbounded preceding gaps. -/
theorem first_9800 (sieve : DHL 50) :
    100 ≤ (window (scaled PreGap 6) 0 9800).card :=
  many_multiples sieve 100

end PrimeGaps

namespace PrimeGaps





end PrimeGaps
end

theorem solution : PrimeGaps.DHL 50 → 100 ≤ (PrimeGaps.window (PrimeGaps.scaled PrimeGaps.PreGap 6) 0 9800).card := @PrimeGaps.first_9800

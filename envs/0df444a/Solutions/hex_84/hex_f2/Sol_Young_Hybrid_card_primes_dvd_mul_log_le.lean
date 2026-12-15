-- Prove2me | solution 1 for Young.Hybrid.card_primes_dvd_mul_log_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:40:17.85443+00:00
-- url     : https://prove2.me/submissions/e7a0a28a-5030-40bf-ad15-2e4e96c40b7b

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Monotonicity of `Δ` in `N` (Young's Lemma 2.1)

If `Ps` is a set of primes `p ≥ P`, none dividing `k`, with `|Ps| log P ≥ 2 (log Q + 2 log N)`, and
`Δ(Q, k, T, Np) ≤ D` for every `p ∈ Ps`, then `Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime`).

The proof is Young's (after Forti–Viola and Heath-Brown): average over `p ∈ Ps`; the moduli `q`
divisible by `p` and the pairs with `p ∣ ab` are rare and cost at most `Δ(Q, k, T, N)/2`; for the
others, `(a, b) ↦ (pa, b)` maps the pairs of size `N` to pairs of size `Np`, and
`λ(pa, b) = ψ(p) p^{it} λ(a, b)` with `|ψ(p) p^{it}| = 1`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-! ### Counting prime divisors -/



/-! ### Multiplying `a` by a prime -/

















/-! ### The argument -/



variable {Θ : ThetaSel}





















end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

/-- At most `log n / log P` primes `≥ P` divide `n ≥ 1`. -/
theorem solution (Ps : Finset ℕ) (hprime : ∀ p ∈ Ps, p.Prime) {P : ℝ}
    (hP : 1 < P) (hpP : ∀ p ∈ Ps, P ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    ((Ps.filter (· ∣ n)).card : ℝ) * Real.log P ≤ Real.log n := by
  have hdvd : (∏ p ∈ Ps.filter (· ∣ n), p) ∣ n :=
    Finset.prod_primes_dvd n (fun p hp ↦ (hprime p (mem_filter.1 hp).1).prime)
      (fun p hp ↦ (mem_filter.1 hp).2)
  have hle : (∏ p ∈ Ps.filter (· ∣ n), p) ≤ n := Nat.le_of_dvd (by omega) hdvd
  have h1 : P ^ (Ps.filter (· ∣ n)).card ≤ ((∏ p ∈ Ps.filter (· ∣ n), p : ℕ) : ℝ) := by
    push_cast
    rw [← prod_const]
    exact prod_le_prod (fun _ _ ↦ by linarith) (fun p hp ↦ hpP p (mem_filter.1 hp).1)
  have h2 : P ^ (Ps.filter (· ∣ n)).card ≤ (n : ℝ) := h1.trans (by exact_mod_cast hle)
  have := Real.log_le_log (by positivity) h2
  rwa [Real.log_pow] at this

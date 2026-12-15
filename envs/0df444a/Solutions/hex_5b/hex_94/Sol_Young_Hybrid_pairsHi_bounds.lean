-- Prove2me | solution 1 for Young.Hybrid.pairsHi_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:40.672406+00:00
-- url     : https://prove2.me/submissions/3e7fbd46-635c-412c-b789-52abab6b12cd

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Mathlib

/-!
# Young's trivial bound (1.5)

`Δ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)` (`trivial_bound`).

Split the pairs `(a, b)` according to `b ≤ √N` or `b > √N` (then `a < √N`). In the first part,
`∑_{a,b} α_{a,b} λ(a, b) = ∑_{b ≤ √N} \bar{ψ(b)} b^{−it} ∑_{a ≤ N/b} α_{a,b} ψ(a) a^{it}`; Cauchy–Schwarz
with weights `1/b`, `b` and the hybrid large sieve (`hybridLargeSieve`) for each inner sum, of
length `N/b`, give `(∑_{b ≤ √N} 1/b) ∑_b b (Q²kT + N/b) ∑_a |α_{a,b}|²`. The second part is the same
with `a` and `b` exchanged (and `α` conjugated).
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {Q k : ℕ}













/-! ### The pointwise split -/





















/-! ### The trivial bound -/













end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem solution {N : ℝ} : ∀ p ∈ pairsHi N,
    (1 ≤ p.2 ∧ p.2 ≤ ⌊N / p.1⌋₊) ∧ (1 ≤ p.1 ∧ p.1 ≤ ⌊Real.sqrt N⌋₊) := by
  intro p hp
  unfold pairsHi at hp
  rw [mem_filter] at hp
  obtain ⟨h1, h2, h3⟩ := mem_pairs hp.1
  have ha : (0 : ℝ) < p.1 := by exact_mod_cast h1
  have hb : (0 : ℝ) < p.2 := by exact_mod_cast h2
  refine ⟨⟨h2, Nat.le_floor ?_⟩, ⟨h1, Nat.le_floor ?_⟩⟩
  · rw [le_div_iff₀ ha]; linarith
  · apply Real.le_sqrt_of_sq_le
    have h4 := not_le.1 hp.2
    by_contra h5
    push Not at h5
    have h6 : (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 ≤ N ^ 2 := by
      have := mul_le_mul h3 h3 (by positivity) (le_trans (by positivity) h3)
      nlinarith
    nlinarith

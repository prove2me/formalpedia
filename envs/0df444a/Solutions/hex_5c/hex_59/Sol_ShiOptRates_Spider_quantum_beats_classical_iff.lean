-- Prove2me | solution 1 for ShiOptRates.Spider.quantum_beats_classical_iff
-- status  : ACCEPTED   (prove)
-- author  : @Goku
-- created : 2026-09-08T22:40:19.070334+00:00
-- url     : https://prove2.me/submissions/7acf380d-068a-4db5-80bc-edd5c208ba8d

/-
Derived from lean-optrates -- https://github.com/shiy1022/lean-optrates
  commit 4c0b84980914ea7f9007510d92bcd60e91ad8448
  file   Optrates/Spider.lean
Original work Copyright (c) 2026 Yueheng Shi, released under the Apache License,
Version 2.0.  The original copyright and author notices are retained below.

MODIFICATIONS made for publication on Prove2me: declarations not reachable from
the published targets were removed by declaration-graph skeleton subtraction;
project imports were rewritten to platform `Definitions.Def_*` / `Theorems.Thm_*`
modules; the root namespace `OptRates` was renamed to `ShiOptRates`; the enclosing `namespace` is replaced by `section`+`open` and the target
theorem is renamed to `solution`; 
no statement or proof was otherwise altered.

Built against Mathlib (Apache-2.0) at revision 0df444a360eaa60ab8c11dca51a86af692955474.
-/
import Definitions.hex_b1.hex_b7.Def_ShiOptrates_Cost
import Definitions.hex_e2.hex_77.Def_ShiOptrates_FunctionClass
import Definitions.hex_c1.hex_fa.Def_ShiOptrates_Spider
import Definitions.hex_73.hex_81.Def_ShiOptrates_Stochastic_Bridge
import Definitions.hex_d0.hex_d5.Def_ShiOptrates_Stochastic_Recursion
import Definitions.hex_14.hex_32.Def_ShiOptrates_Stochastic_VariancePurchase
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Martingale.Basic



/-
Copyright (c) 2026 Yueheng Shi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yueheng Shi
-/

/-!
# L4 / GL4 — SPIDER and Q-SPIDER

The recursive variance-reduction rate, at both cost exponents.

SPIDER (Fang et al. 2018) refreshes a full gradient estimate every `q` steps and, in
between, updates it by an estimate of the *increment* `∇f(xₜ) - ∇f(xₜ₋₁)`.  Under mean-
squared smoothness the increment is small — its variance is at most `ℓ²‖xₜ - xₜ₋₁‖²` — so
it can be estimated cheaply, and the accumulated error over an epoch is controlled by
`Stochastic.accumulation_sq`.

Q-SPIDER (Sidford–Zhang, arXiv:2308.01582, Algorithm 7) is the *same algorithm with the
same schedule*, with the classical variance-reduction step replaced by their quantum
variance reduction (their Theorem 4), which delivers an **unbiased** estimate of variance
`σ̂²` at price `√d · scale / σ̂` instead of the classical `scale² / σ̂²`.

So the two published rates, `ε⁻³` and `√d ε⁻⁵ᐟ²`, are the *same schedule* priced at two
cost exponents.  That is what `spider_queries_classical` and `spider_queries_quantum`
below establish, in closed form with explicit constants.

## Main definitions

* `MeanSquaredSmooth` — `E‖G x ω - G y ω‖² ≤ ℓ²‖x - y‖²`, the function class SPIDER needs.
* `mePrice scale σhat p a` — `a · (scale/σhat)^p`: mean-estimation price, classical at
  `p = 2, a = 1` and quantum at `p = 1, a = √d`.
* `spiderTotal` — the query bill of Algorithm 7's schedule at a given exponent.

## Main results

* `increment_variance_le` — the increment-variance bound, and `increment_variance_le_sq`
  its specialization at the algorithm's normalized step `ε/ℓ`.
* `epoch_error_le` — the accumulated epoch error, via `accumulation_sq`.
* `schedule_budget` — **the schedule verification**: Algorithm 7's `(q, σ̂₁, σ̂₂)` spend
  exactly `3ε²/1600` of error budget, so the claimed accuracy holds with slack.
* `spider_queries_classical` — `≍ 2.56·10⁷ · ℓ Δ σ / ε³`.
* `spider_queries_quantum` — `≍ 6.4·10⁴ √10 · ℓ Δ √(dσ) / ε⁵ᐟ²`.
* `quantum_beats_classical_iff` — the crossover: the quantum bill is smaller exactly when
  `d ε < 16000 σ`.  The dimension-versus-accuracy tradeoff, with the constant.

## What this file does and does not establish

It reproduces the **query complexity** of both algorithms, with explicit constants, and the
epoch error control that makes the schedule valid.  It does *not* prove that Algorithm 7's
output is an `ε`-critical point: that is Fang et al.'s Theorem 1, which Sidford–Zhang also
import rather than reprove (their Theorem 9).  The formalization therefore mirrors the
structure of the published proof exactly — correctness cited, query count computed — and
the correctness half remains open.  Closing it means formalizing SPIDER's descent argument
under the normalized step and the `‖vₜ‖ ≤ 2ε` early return.
-/

section
open ShiOptRates
open ShiOptRates.Spider

open MeasureTheory Finset
open scoped InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The function class -/

/-! ### The epoch error, via the accumulation law -/

variable [IsProbabilityMeasure μ] [CompleteSpace E]

end

/-! ### The schedule and the query bill

From here everything is arithmetic on Algorithm 7's stated parameters:

`q = 20σ/ε`, `σ̂₁ = ε/40`, `σ̂₂ = (ε/40)·√(ε/(10σ))`, budget `𝒯 = 1600 ℓΔ/ε²`.
-/

section
open ShiOptRates
open ShiOptRates.Spider

theorem solution (ℓ Δ σ ε d : ℝ) (hℓ : 0 < ℓ) (hΔ : 0 < Δ)
    (hσ : 0 < σ) (hε : 0 < ε) (hd : 0 ≤ d) :
    quantumIncrement ℓ Δ σ ε d < classicalIncrement ℓ Δ σ ε ↔ d * ε < 16000 * σ := by
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hεsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have hprod : Real.sqrt d * Real.sqrt (10 * σ) * Real.sqrt ε
      = Real.sqrt (10 * d * σ * ε) := by
    rw [← Real.sqrt_mul hd, ← Real.sqrt_mul (by positivity)]
    ring_nf
  -- reduce the bill comparison to `√d · √(10σ) · √ε < 400 σ`
  have step1 : quantumIncrement ℓ Δ σ ε d < classicalIncrement ℓ Δ σ ε
      ↔ Real.sqrt d * Real.sqrt (10 * σ) * Real.sqrt ε < 400 * σ := by
    rw [quantumIncrement, classicalIncrement,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    set C : ℝ := 64000 * ℓ * Δ * (ε ^ 2 * Real.sqrt ε) with hC
    have hCpos : 0 < C := by rw [hC]; positivity
    have hL : 64000 * ℓ * Δ * Real.sqrt d * Real.sqrt (10 * σ) * ε ^ 3
        = C * (Real.sqrt d * Real.sqrt (10 * σ) * Real.sqrt ε) := by
      rw [hC, show ε ^ 3 = ε ^ 2 * (Real.sqrt ε * Real.sqrt ε) by rw [hεsq]; ring]
      ring
    have hR : 25600000 * ℓ * Δ * σ * (ε ^ 2 * Real.sqrt ε) = C * (400 * σ) := by
      rw [hC]; ring
    rw [hL, hR]
    exact ⟨fun h => lt_of_mul_lt_mul_left h hCpos.le,
      fun h => mul_lt_mul_of_pos_left h hCpos⟩
  rw [step1, hprod, Real.sqrt_lt' (by positivity : (0 : ℝ) < 400 * σ)]
  have h10 : (0 : ℝ) < 10 * σ := by linarith
  constructor
  · intro h
    have hmul : (10 * σ) * (d * ε) < (10 * σ) * (16000 * σ) := by nlinarith [h]
    exact lt_of_mul_lt_mul_left hmul h10.le
  · intro h
    have hmul := mul_lt_mul_of_pos_left h h10
    nlinarith [hmul]

/-! ### The correctness half: the algorithm cannot run forever without returning

Algorithm 7 takes a *normalized* step of length `ε/ℓ` in the direction `-vₜ/‖vₜ‖`, and
returns `xₜ` as soon as `‖vₜ‖ ≤ 2ε`.  The content of correctness is that it must return
soon: while `‖vₜ‖ > 2ε` and the estimate is `ε`-accurate, every step buys `ε²/(2ℓ)` of
objective decrease, so at most `2ℓΔ₀/ε²` such steps can occur.

Everything here is deterministic, conditioned on the accuracy event `‖vₜ - ∇f(xₜ)‖ ≤ ε`;
`epoch_error_le` is what makes that event likely.  The remaining gap to Fang et al.'s
Theorem 1 is the probabilistic wrapper — bounding `E‖e_τ‖` at the *random* return time `τ`,
where conditioning on `τ = k` breaks the unconditional variance bound.  That step, and only
that step, is still open. -/

section Correctness

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {ℓ ε : ℝ}

end Correctness

end

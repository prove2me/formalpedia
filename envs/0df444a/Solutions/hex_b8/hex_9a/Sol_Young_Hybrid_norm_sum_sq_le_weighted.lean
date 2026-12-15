-- Prove2me | solution 1 for Young.Hybrid.norm_sum_sq_le_weighted
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:42:34.28282+00:00
-- url     : https://prove2.me/submissions/a04175f6-404d-4d22-bc0c-b3af7063602c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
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

/-- Weighted Cauchy–Schwarz: `|∑_{b ≤ B} c_b x_b|² ≤ (∑_{b ≤ B} 1/b) ∑_{b ≤ B} b |x_b|²` when
`|c_b| ≤ 1`. -/
theorem solution (B : ℕ) (c x : ℕ → ℂ) (hc : ∀ b, ‖c b‖ ≤ 1) :
    ‖∑ b ∈ Icc 1 B, c b * x b‖ ^ 2 ≤
      (∑ b ∈ Icc 1 B, (1 / (b : ℝ))) * ∑ b ∈ Icc 1 B, (b : ℝ) * ‖x b‖ ^ 2 := by
  have h1 : ‖∑ b ∈ Icc 1 B, c b * x b‖ ≤ ∑ b ∈ Icc 1 B, ‖x b‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc b)
  have h2 : (∑ b ∈ Icc 1 B, ‖x b‖) ^ 2 ≤
      (∑ b ∈ Icc 1 B, (1 / Real.sqrt b) ^ 2) * ∑ b ∈ Icc 1 B, (Real.sqrt b * ‖x b‖) ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (Icc 1 B) (fun b : ℕ ↦ 1 / Real.sqrt b)
      (fun b ↦ Real.sqrt b * ‖x b‖)
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine sum_congr rfl fun b hb ↦ ?_
    have : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.2 (by exact_mod_cast (mem_Icc.1 hb).1)
    field_simp
  have h3 : ∀ b ∈ Icc 1 B, (1 / Real.sqrt (b : ℝ)) ^ 2 = 1 / (b : ℝ) := fun b _ ↦ by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow]
  have h4 : ∀ b ∈ Icc 1 B, (Real.sqrt (b : ℝ) * ‖x b‖) ^ 2 = (b : ℝ) * ‖x b‖ ^ 2 := fun b _ ↦ by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [sum_congr rfl h3, sum_congr rfl h4] at h2
  calc ‖∑ b ∈ Icc 1 B, c b * x b‖ ^ 2 ≤ (∑ b ∈ Icc 1 B, ‖x b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

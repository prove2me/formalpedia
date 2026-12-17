-- Prove2me | solution 1 for Young.Hybrid.norm_gwM_mul_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:50:02.485694+00:00
-- url     : https://prove2.me/submissions/e853f668-4b06-4fc2-a33d-8b25eeca3de1

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Theorems.hex_0a.hex_b7.Thm_Young_Hybrid_exp_neg_sq_mul_pow_le
import Theorems.hex_12.hex_ed.Thm_Young_Hybrid_gwC_pos
import Theorems.hex_a8.hex_c2.Thm_Young_Hybrid_norm_gwM
import Mathlib

/-!
# Contour shifts against the Gaussian Mellin weight (Theorem 1.5, stages D and E)

`gauss_shift`: let `σ₀ < s₀ < σ₁` (with `s₀` real) and `Z = E/(s - s₀) + F` on an open set
containing the closed strip `σ₀ ≤ Re s ≤ σ₁`, with `E, F` holomorphic there and
`‖Z(s)‖ ≤ K (1 + |Im s|)^A` on the strip for `|Im s| ≥ 1`. Then
`∫ w̃(σ₁ + iy) X^{σ₁+iy} Z(σ₁ + iy) dy = 2π w̃(s₀) X^{s₀} E(s₀) + ∫ w̃(σ₀ + iy) X^{σ₀+iy} Z(σ₀ + iy) dy`.

Only polynomial growth of `Z` is needed, because `|w̃(σ + iy)| ≍ exp((σ² - y²)/4)`.
-/

open MeasureTheory Set Complex Filter Topology

namespace Young.Hybrid












end Young.Hybrid



open MeasureTheory Set Complex Filter Topology
open Young
open Young.Hybrid

/-- `|w̃(σ + iy)| (1 + |y|)^n ≤ C` uniformly for `|σ| ≤ B`. -/
theorem solution (n : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ y : ℝ, |σ| ≤ B → ‖gwM (σ + y * I)‖ * (1 + |y|) ^ n ≤ C := by
  refine ⟨gwC * Real.sqrt Real.pi * Real.exp (B ^ 2 / 4) * (n.factorial * Real.exp 2),
    by have := gwC_pos; positivity, fun σ y hσ ↦ ?_⟩
  rw [norm_gwM]
  have hσ2 : σ ^ 2 ≤ B ^ 2 := by
    have := sq_abs σ; nlinarith [abs_nonneg σ]
  have e : Real.exp ((σ ^ 2 - y ^ 2) / 4) = Real.exp (σ ^ 2 / 4) * Real.exp (-(y ^ 2) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have h1 : Real.exp (σ ^ 2 / 4) ≤ Real.exp (B ^ 2 / 4) := Real.exp_le_exp.2 (by linarith)
  have h2 := exp_neg_sq_mul_pow_le n y
  have hc : 0 ≤ gwC * Real.sqrt Real.pi := by have := gwC_pos; positivity
  calc gwC * Real.sqrt Real.pi * (Real.exp (σ ^ 2 / 4) * Real.exp (-(y ^ 2) / 4)) * (1 + |y|) ^ n
      = gwC * Real.sqrt Real.pi * Real.exp (σ ^ 2 / 4) *
          (Real.exp (-(y ^ 2) / 4) * (1 + |y|) ^ n) := by ring
    _ ≤ gwC * Real.sqrt Real.pi * Real.exp (B ^ 2 / 4) * (n.factorial * Real.exp 2) := by
        gcongr

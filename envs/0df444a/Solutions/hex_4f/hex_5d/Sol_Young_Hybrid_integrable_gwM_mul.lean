-- Prove2me | solution 1 for Young.Hybrid.integrable_gwM_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:55:49.411114+00:00
-- url     : https://prove2.me/submissions/e22acc8d-3761-4108-916a-3a271558fda6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_a3.hex_18.Thm_Young_Hybrid_continuous_gwM_line
import Theorems.hex_bb.hex_bb.Thm_Young_Hybrid_integrable_of_decay_g
import Theorems.hex_96.hex_87.Thm_Young_Hybrid_norm_gwM_mul_pow_le
import Mathlib

/-!
# The elementary side (Theorem 1.5, stage D)

For a finite family `x ∈ I` with moduli `q_x`, coefficients `c_x(a, b)` and a large-sieve bound
`D` on the coprime pairs `P` (`SieveHyp`), consider

`S = Σ_{(a,b) ∈ P} Σ_{g ≥ 1} w(g²ab/N) |Σ_{x : (g, q_x k) = 1} c_x(a, b)|²`.

Expanding the square, the `g`-sum of each pair `(x₁, x₂)` is `gsum_mellin` with `m = q₁q₂k`. The
polar terms give the main term
`M = Σ_{(a,b)} Σ_{x₁,x₂} \bar c_{x₁} c_{x₂} w̃(1/2) (N/ab)^{1/2} ∏_{p | q₁q₂k}(1 - 1/p) / 2`,
and the line `Re s = ε` is bounded with the e-trick (`etrick_bound`):
`|S - M| ≤ K_ε N^ε D Σ_x τ(q_x) τ(q_x k)² ‖β_x‖²` (`elem_side`).
-/

open Finset Complex MeasureTheory

namespace Young.Hybrid

/-! ### The weight decays like `y^{-2}` -/





/-! ### Expanding the square -/





/-! ### Analytic helpers -/













/-! ### The elementary side -/













end Young.Hybrid



open Finset Complex MeasureTheory
open Young
open Young.Hybrid

theorem solution {σ : ℝ} {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ} {A : ℕ}
    (hb : ∀ t, ‖g t‖ ≤ K * (1 + |t|) ^ A) :
    Integrable fun t : ℝ ↦ gwM (σ + t * I) * g t := by
  obtain ⟨C, hC0, hC⟩ := norm_gwM_mul_pow_le (A + 2) |σ|
  refine integrable_of_decay_g ((continuous_gwM_line σ).mul hg) (K := C * max K 0) (p := 2)
    le_rfl fun t ↦ ?_
  have h1 := hC σ t le_rfl
  have h2 : ‖g t‖ ≤ max K 0 * (1 + |t|) ^ A :=
    (hb t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [norm_mul]
  calc ‖gwM (σ + t * I)‖ * ‖g t‖ * (1 + |t|) ^ 2
      ≤ ‖gwM (σ + t * I)‖ * (max K 0 * (1 + |t|) ^ A) * (1 + |t|) ^ 2 := by gcongr
    _ = (‖gwM (σ + t * I)‖ * (1 + |t|) ^ (A + 2)) * max K 0 := by ring
    _ ≤ C * max K 0 := mul_le_mul_of_nonneg_right h1 (le_max_right _ _)

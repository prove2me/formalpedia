-- Prove2me | solution 1 for Young.Hybrid.continuous_gwM_line
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:27:57.016344+00:00
-- url     : https://prove2.me/submissions/455f25f8-adf3-4b75-886a-32af793ca1b7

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

theorem solution (σ : ℝ) : Continuous fun t : ℝ ↦ gwM (σ + t * I) := by
  unfold gwM; fun_prop

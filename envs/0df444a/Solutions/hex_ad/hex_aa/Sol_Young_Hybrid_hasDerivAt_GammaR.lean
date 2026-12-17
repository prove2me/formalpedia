-- Prove2me | solution 1 for Young.Hybrid.hasDerivAt_GammaR
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:28.386742+00:00
-- url     : https://prove2.me/submissions/40cb37c3-2cdf-4c48-941d-3509c95ede84

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_1e.hex_55.Thm_Young_Hybrid_hasDerivAt_Gamma_rhp
import Mathlib

/-!
# Derivatives of the gamma factor `γ_s(r)` (Theorem 1.5, stage A1)

For `0 < σ₀ ≤ σ ≤ 1/2` and all real `y`, `r` (with `s = σ + iy`):
`|∂_r^j γ_s(r)| ≤ C (1 + |y|)^5 (1 + |r|)^{2σ - 1 - j}` for `j ≤ 2`.

The proof writes `γ' = γ L` with `L = (i/2)(ψ(a₊) - ψ(b₊) - ψ(a₋) + ψ(b₋))`, where
`a₊ = (s + ir)/2`, `b₊ = (1 - s + ir)/2`, `a₋ = (s - ir)/2`, `b₋ = (1 - s - ir)/2`.
Each pair `a, b` differs by `s - 1/2`, and the segment between them stays at distance
`≥ (σ₀/4)(1 + |r|)/(1 + |y|)` from `0`; so the mean value theorem with `|ψ'(z)| ≪ 1/|z|`
bounds `L`, and `ψ'(z) = 1/z + O(|z|^{-2})` bounds `L'`.
-/

open Filter Topology Set Metric

namespace Young.Hybrid















/-! ### Distance from `0` along the segments -/











/-! ### Derivatives -/























/-! ### Bounds for `L` and `L'` -/









/-! ### The derivative bounds -/





end Young.Hybrid



open Filter Topology Set Metric
open Young
open Young.Hybrid

theorem solution {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.Gammaℝ (Complex.Gammaℝ z *
      (Complex.digamma (z / 2) / 2 - Complex.log Real.pi / 2)) z := by
  have hz2 : 0 < (z / 2).re := by simp; linarith
  have h1 : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2))
      ((Real.pi : ℂ) ^ (-z / 2) * Complex.log Real.pi * (-1 / 2)) z := by
    have := ((hasDerivAt_id z).neg.div_const 2).const_cpow (c := (Real.pi : ℂ))
      (Or.inl (by exact_mod_cast Real.pi_ne_zero))
    convert this using 1 <;> first | rfl | (funext w; simp) | simp
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.Gamma (w / 2))
      (Complex.digamma (z / 2) * Complex.Gamma (z / 2) * (1 / 2)) z :=
    (hasDerivAt_Gamma_rhp hz2).comp z ((hasDerivAt_id z).div_const 2)
  have h := h1.mul h2
  have e : Complex.Gammaℝ = fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) := by
    ext w; rfl
  rw [e]
  convert h using 1
  all_goals try (with_reducible_and_instances rfl)
  ring

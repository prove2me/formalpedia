-- Prove2me | solution 1 for Young.Hybrid.scaled_vanish
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:20.80007+00:00
-- url     : https://prove2.me/submissions/2e26574a-5b5d-45cd-8ca6-854f187e0922

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

/-!
# Archimedean separation of variables (Theorem 1.5, stage A2: Young's Lemma 4.3)

For a smooth bump `φ` supported in `[-2, 2]`, `T′ ≥ 1` with `T′ ≤ 2(1 + T′|x|)` on the support
(so `|r| ≍ T′` there, or `T′ = 1`), and `s = σ + iy` with `0 < σ₀ ≤ σ ≤ 1/2`, the function
`f(r) = γ_s(r) φ(r/T′)` is the inverse Fourier transform of `η = 𝓕 f`, and
`∫ |η| ≤ C M_φ (1 + |y|)^5 (T′)^{2σ - 1}` (`archSep`). Here `M_φ` bounds `φ, φ′, φ″`.

Proof: `|η(u)| ≤ ∫|f|` and `(2πu)²|η(u)| ≤ ∫|f″|`, so `(1 + (T′u)²)|η(u)| ≤ ∫|f| + T′²∫|f″|`;
integrate `(1 + (T′u)²)⁻¹`. The derivative bounds come from `gammaFac_deriv_bounds`.
-/

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff

namespace Young.Hybrid

/-! ### Smoothness of `r ↦ γ_s(r)` -/





/-! ### `L¹` bound for the Fourier transform from two derivatives -/





/-! ### The localized gamma factor -/

















/-! ### Pointwise bounds -/







/-! ### Lemma 4.3′ -/



end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem solution {φ : ℝ → ℝ} {x : ℝ} (h : x ∉ tsupport φ) :
    φ x = 0 ∧ deriv φ x = 0 ∧ deriv (deriv φ) x = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport h, ?_, ?_⟩
  · by_contra h'
    exact h (support_deriv_subset (Function.mem_support.mpr h'))
  · by_contra h'
    exact h (tsupport_deriv_subset (support_deriv_subset (Function.mem_support.mpr h')))

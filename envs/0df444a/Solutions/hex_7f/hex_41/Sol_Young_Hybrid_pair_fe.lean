-- Prove2me | solution 1 for Young.Hybrid.pair_fe
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:50:57.506593+00:00
-- url     : https://prove2.me/submissions/db3c7c5f-b14f-43e8-8269-7bbcdd118e19

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_a8.hex_b5.Thm_Young_Hybrid_eulerFac_ne_zero
import Theorems.hex_a6.hex_e9.Thm_Young_Hybrid_lfun_fe
import Mathlib

/-!
# The pair kernel and its Mellin form (Theorem 1.5, stage E)

For a Dirichlet character `χ` mod `M`, `u ∈ ℝ` and `N > 0`, the *pair kernel* is
`K_χ(u) = Σ_{m,n ≥ 1} w(mn/N) χ(m) \bar χ(n) (m/n)^{iu}`.
After opening the square in `S_∞`, each pair of family members contributes `K_ξ(t₂ - t₁)` with
`ξ = \bar ψ₁ ψ₂`. Mellin inversion gives (`pairKernel_mellin`)
`K_χ(u) = (1/2π) ∫ w̃(2 + it) N^{2+it} L(2 + it - iu, χ) L(2 + it + iu, χ⁻¹) dt`.
-/

open Complex MeasureTheory

namespace Young.Hybrid















/-! ### Shifting to `Re s = -ε` off the diagonal -/





/-! ### The functional equation on `Re s = -ε` -/







end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

/-- **The functional equation for the pair kernel's Dirichlet series.** For `χ` induced by a
primitive even `χ*` mod `q`, on `Re s < 0`:
`L(s - iu, χ) L(s + iu, χ⁻¹) = R(s, u) q^{1-2s} γ_{1-s}(u) L(1-s-iu, χ) L(1-s+iu, χ⁻¹)`,
with `R(s, u) = E(s - iu) E'(s + iu) / (E(1 - s - iu) E'(1 - s + iu))`. -/
theorem solution {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) {χs : DirichletCharacter ℂ q}
    (hp : χs.IsPrimitive) (he : χs.Even) {s : ℂ} (hs : s.re < 0) (u : ℝ) :
    (DirichletCharacter.changeLevel hqM χs).LFunction (s - (u : ℂ) * I) *
        (DirichletCharacter.changeLevel hqM χs)⁻¹.LFunction (s + (u : ℂ) * I) =
      (eulerFac M χs (s - (u : ℂ) * I) * eulerFac M χs⁻¹ (s + (u : ℂ) * I) /
          (eulerFac M χs (1 - s - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I))) *
        ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u) *
        ((DirichletCharacter.changeLevel hqM χs).LFunction (1 - s - (u : ℂ) * I) *
          (DirichletCharacter.changeLevel hqM χs)⁻¹.LFunction (1 - s + (u : ℂ) * I)) := by
  have hinv : (DirichletCharacter.changeLevel hqM χs)⁻¹ =
      DirichletCharacter.changeLevel hqM χs⁻¹ := (map_inv _ _).symm
  rw [hinv]
  have hre1 : 1 < (1 - s).re := by simp; linarith
  have L1 : ∀ (ψ : DirichletCharacter ℂ q) (w : ℂ), (w.re < 0 ∨ 1 < w.re) →
      (DirichletCharacter.changeLevel hqM ψ).LFunction w = ψ.LFunction w * eulerFac M ψ w := by
    intro ψ w hw
    refine DirichletCharacter.LFunction_changeLevel hqM ψ (Or.inr fun h ↦ ?_)
    rw [h] at hw; norm_num at hw
  have r1 : (s - (u : ℂ) * I).re < 0 := by simpa using hs
  have r2 : (s + (u : ℂ) * I).re < 0 := by simpa using hs
  have r3 : 1 < (1 - s - (u : ℂ) * I).re := by simpa using hre1
  have r4 : 1 < (1 - s + (u : ℂ) * I).re := by simpa using hre1
  rw [L1 χs _ (Or.inl r1), L1 χs⁻¹ _ (Or.inl r2), L1 χs _ (Or.inr r3), L1 χs⁻¹ _ (Or.inr r4)]
  have hfe := lfun_fe hp he (s := 1 - s) (by linarith) (Or.inr (ne_of_gt hre1)) u
  have e1 : 1 - (1 - s) - (u : ℂ) * I = s - (u : ℂ) * I := by ring
  have e2 : 1 - (1 - s) + (u : ℂ) * I = s + (u : ℂ) * I := by ring
  have e3 : 2 * (1 - s) - 1 = 1 - 2 * s := by ring
  rw [e1, e2, e3] at hfe
  have n3 := eulerFac_ne_zero M χs (w := 1 - s - (u : ℂ) * I) (by linarith)
  have n4 := eulerFac_ne_zero M χs⁻¹ (w := 1 - s + (u : ℂ) * I) (by linarith)
  calc χs.LFunction (s - (u : ℂ) * I) * eulerFac M χs (s - (u : ℂ) * I) *
        (χs⁻¹.LFunction (s + (u : ℂ) * I) * eulerFac M χs⁻¹ (s + (u : ℂ) * I))
      = (χs.LFunction (s - (u : ℂ) * I) * χs⁻¹.LFunction (s + (u : ℂ) * I)) *
          (eulerFac M χs (s - (u : ℂ) * I) * eulerFac M χs⁻¹ (s + (u : ℂ) * I)) := by ring
    _ = _ := by
      rw [hfe]
      field_simp

-- Prove2me | solution 1 for FiniteEnergyPlane.contDiff_of_contDiff_comp_of_injective_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T16:47:26.524008+00:00
-- url     : https://prove2.me/submissions/5bb4b85f-1c08-462d-b745-b3c349008c77

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem smc_contDiff_of_contDiff_comp_of_injective_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (e : ℂ → F) (he : ContDiff ℝ ∞ e) (c : ℝ → ℂ)
    (hc : Continuous c) (hinj : ∀ t, Function.Injective (fderiv ℝ e (c t)))
    (hec : ContDiff ℝ ∞ (fun t => e (c t))) : ContDiff ℝ ∞ c := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  set D : ℂ →L[ℝ] F := fderiv ℝ e (c t₀)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (D : ℂ →ₗ[ℝ] F)
    (LinearMap.ker_eq_bot.2 (hinj t₀))
  let L : F →L[ℝ] ℂ := LinearMap.toContinuousLinearMap g
  have hLD : L.comp D = ContinuousLinearMap.id ℝ ℂ := by
    ext1 z
    exact LinearMap.congr_fun hg z
  let h : ℂ → ℂ := fun z => L (e z)
  have hh : ContDiff ℝ ∞ h := L.contDiff.comp he
  have hde : HasFDerivAt e D (c t₀) :=
    ((he.differentiable (by simp)) (c t₀)).hasFDerivAt
  have hdh : HasFDerivAt h ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (c t₀) := by
    have := L.hasFDerivAt.comp (c t₀) hde
    rw [hLD] at this
    exact this
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hhA : ContDiffAt ℝ ∞ h (c t₀) := hh.contDiffAt
  have hinv := ContDiffAt.to_localInverse hhA hdh hn
  have hleft : ∀ᶠ z in 𝓝 (c t₀), ContDiffAt.localInverse hhA hdh hn (h z) = z :=
    (ContDiffAt.hasStrictFDerivAt' hhA hdh hn).eventually_left_inverse
  have hev : ∀ᶠ t in 𝓝 t₀, ContDiffAt.localInverse hhA hdh hn (h (c t)) = c t :=
    hc.continuousAt.eventually hleft
  have hcomp : ContDiffAt ℝ ∞ (fun t => ContDiffAt.localInverse hhA hdh hn (h (c t))) t₀ := by
    have h2 : ContDiffAt ℝ ∞ (fun t => h (c t)) t₀ := (L.contDiff.comp hec).contDiffAt
    exact hinv.comp t₀ h2
  exact hcomp.congr_of_eventuallyEq (hev.mono fun t ht => ht.symm)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (e : ℂ → F) (he : ContDiff ℝ ∞ e) (c : ℝ → ℂ)
    (hc : Continuous c) (hinj : ∀ t, Function.Injective (fderiv ℝ e (c t)))
    (hec : ContDiff ℝ ∞ (fun t => e (c t))) : ContDiff ℝ ∞ c :=
  smc_contDiff_of_contDiff_comp_of_injective_fderiv e he c hc hinj hec

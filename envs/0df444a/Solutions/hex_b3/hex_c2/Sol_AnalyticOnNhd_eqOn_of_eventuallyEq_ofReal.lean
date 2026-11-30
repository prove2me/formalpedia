-- Prove2me | solution 1 for AnalyticOnNhd.eqOn_of_eventuallyEq_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:25:43.296679+00:00
-- url     : https://prove2.me/submissions/14d0cb82-73ba-434d-87ab-93dd4b665d22

module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness

set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Topology
public section
noncomputable section
namespace AnalyticOnNhd
theorem _root_.solution {U : Set ℂ} {F G : ℂ → ℂ}
    {x₀ : ℝ} (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U)
    (hU : IsPreconnected U) (hx₀ : (x₀ : ℂ) ∈ U)
    (hEq : ∀ᶠ x : ℝ in 𝓝 x₀, F (x : ℂ) = G (x : ℂ)) : Set.EqOn F G U := by
  let wR : ℕ → ℝ := fun n ↦ x₀ + (n + 1 : ℝ)⁻¹
  let w : ℕ → ℂ := fun n ↦ (wR n : ℂ)
  have hwR : Tendsto wR atTop (𝓝 x₀) := by
    simpa [wR] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hw : Tendsto w atTop (𝓝 (x₀ : ℂ)) := by
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hwR
  have hwne : ∀ n, w n ≠ (x₀ : ℂ) := by
    intro n h
    have hr : x₀ + (n + 1 : ℝ)⁻¹ = x₀ := Complex.ofReal_injective h
    have : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    linarith
  have hwithin : Tendsto w atTop (𝓝[≠] (x₀ : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw, Eventually.of_forall hwne⟩
  have hagree : ∀ᶠ n : ℕ in atTop, F (w n) = G (w n) := by
    filter_upwards [hwR.eventually hEq] with n hn
    exact hn
  exact hF.eqOn_of_preconnected_of_frequently_eq hG hU hx₀
    (hwithin.frequently hagree.frequently)
end AnalyticOnNhd

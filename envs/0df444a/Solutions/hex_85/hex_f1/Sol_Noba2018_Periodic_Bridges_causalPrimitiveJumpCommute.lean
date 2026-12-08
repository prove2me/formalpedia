-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalPrimitiveJumpCommute
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:55:44.355646+00:00
-- url     : https://prove2.me/submissions/d85131f9-3e86-4121-a185-bcef19c9304f

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e2.hex_49.Thm_Noba2018_Periodic_Bridges_integrableProductOfSignedSections
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) [SFinite L.ν]
    (s : ℝ) (U C ρ : ℝ → ℝ) (hU : Measurable U) (hρ : Measurable ρ)
    (hρp : ∀ u ∈ Ioo (0:ℝ) s, 0 ≤ ρ u) :
    let μ := volume.restrict (Ioo (0 : ℝ) s)
    let ν := L.ν.restrict (Iio (0 : ℝ))
    let J := SpectrallyNegativeLevy.generatorIntegrand
    let B (p : ℝ × ℝ) := ρ p.1*J U (s-p.1) p.2
    (∀ y ≤ 0, Integrable (fun u => ρ u*U (s+y-u)) μ) →
    Integrable (fun u => ρ u*deriv U (s-u)) μ →
    (∀ y ≤ 0, C (s+y) = ∫ u, ρ u*U (s+y-u) ∂μ) →
    deriv C s = (∫ u, ρ u*deriv U (s-u) ∂μ) →
    L.GeneratorIntegrable C s →
    (∀ x > 0, ∀ z < 0, if -1 < z then 0 ≤ J U x z else J U x z ≤ 0) →
    Integrable B (μ.prod ν) ∧ (∀ᵐ z ∂ν, J C s z = ∫ u, B (u,z) ∂μ) := by
  dsimp only
  let μ := volume.restrict (Ioo (0 : ℝ) s)
  let ν := L.ν.restrict (Iio (0 : ℝ))
  let J := SpectrallyNegativeLevy.generatorIntegrand
  let B (p : ℝ × ℝ) := ρ p.1*J U (s-p.1) p.2
  intro hi hD hC hCD hCi hSign
  have H (z : ℝ) (hz : z < 0) :
      Integrable (fun u => B (u,z)) μ ∧ J C s z = ∫ u, B (u,z) ∂μ := by
    let k := z*(Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) z
    have e (u : ℝ) : B (u,z) =
        ρ u*U (s+z-u)-ρ u*U (s-u)-k*(ρ u*deriv U (s-u)) := by
      dsimp [B,J,k,SpectrallyNegativeLevy.generatorIntegrand]
      rw [show s-u+z = s+z-u by ring]
      ring
    have h₁ : Integrable (fun u => ρ u*U (s+z-u)) μ := hi z hz.le
    have h₀ : Integrable (fun u => ρ u*U (s-u)) μ := by simpa only [add_zero] using hi 0 le_rfl
    have hK : Integrable (fun u => k*(ρ u*deriv U (s-u))) μ := hD.const_mul k
    rw [funext e]
    refine ⟨(h₁.sub h₀).sub hK,?_⟩
    have e₁ : (∫ u, ρ u*U (s+z-u)-ρ u*U (s-u) ∂μ) =
        (∫ u, ρ u*U (s+z-u) ∂μ)-(∫ u, ρ u*U (s-u) ∂μ) := by
      simpa only [Pi.sub_apply] using integral_sub h₁ h₀
    have e₂ : (∫ u, ρ u*U (s+z-u)-ρ u*U (s-u)-k*(ρ u*deriv U (s-u)) ∂μ) =
        (∫ u, ρ u*U (s+z-u)-ρ u*U (s-u) ∂μ)-(∫ u, k*(ρ u*deriv U (s-u)) ∂μ) := by
      simpa only [Pi.sub_apply] using integral_sub (h₁.sub h₀) hK
    rw [e₂,e₁,integral_const_mul,← hC z hz.le,← hCD]
    have hC0 := hC 0 le_rfl
    simp only [add_zero] at hC0
    rw [← hC0]
    dsimp [J,k,SpectrallyNegativeLevy.generatorIntegrand]
    ring
  have hNeg : ∀ᵐ z ∂ν, z < 0 := ae_restrict_mem measurableSet_Iio
  have hPos : ∀ᵐ u ∂μ, u ∈ Ioo (0 : ℝ) s := ae_restrict_mem measurableSet_Ioo
  have hEq : ∀ᵐ z ∂ν, J C s z = ∫ u, B (u,z) ∂μ := hNeg.mono fun z hz => (H z hz).2
  have hS : ∀ᵐ z ∂ν, (∀ᵐ u ∂μ, 0 ≤ B (u,z)) ∨ (∀ᵐ u ∂μ, B (u,z) ≤ 0) := by
    filter_upwards [hNeg] with z hz
    by_cases h : -1 < z
    · exact Or.inl (hPos.mono fun u hu => mul_nonneg (hρp u hu)
        (by simpa only [J,if_pos h] using hSign (s-u) (sub_pos.mpr hu.2) z hz))
    · exact Or.inr (hPos.mono fun u hu => mul_nonpos_of_nonneg_of_nonpos (hρp u hu)
        (by simpa only [J,if_neg h] using hSign (s-u) (sub_pos.mpr hu.2) z hz))
  have hM : Measurable B := by
    have hU1 : Measurable (deriv U) := measurable_deriv _
    have hi0 : Measurable ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
      (show Measurable (1 : ℝ → ℝ) from measurable_const).indicator measurableSet_Ioo
    dsimp [B,J,SpectrallyNegativeLevy.generatorIntegrand]
    fun_prop
  exact ⟨Noba2018.Periodic.Bridges.integrableProductOfSignedSections μ ν B hM.aestronglyMeasurable
    (hNeg.mono fun z hz => (H z hz).1) hS (hCi.congr hEq),hEq⟩

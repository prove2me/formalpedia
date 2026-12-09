-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.verificationCutoffProfile
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:05:19.420933+00:00
-- url     : https://prove2.me/submissions/b0fb332c-660f-463b-9574-49b772c1b089

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_ea.hex_4e.Thm_Renaud2019_Parisian_Bridges_contDiffOneFromOneSidedFit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Metric AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f : ℝ → ℝ) (hf : VerificationRegular L f) (hn : ∀ y, 0 ≤ f y)
    (R : ℝ) (hR : 0 < R) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ f y) ∧
      (∀ y ≤ -(R+3), g y = 0) ∧ (∀ y ≥ R+3, g y = 0) ∧
      (∀ y ∈ Ioo (-(R+2)) (R+2), g =ᶠ[𝓝 y] f) ∧
      ContDiffOn ℝ 1 g (Ici 0) ∧ ContDiffOn ℝ 2 g (Iic 0) ∧
      (¬ L.BoundedVariation → ContDiff ℝ 1 g ∧ ContDiffOn ℝ 2 g (Ioi 0)) ∧
      (0 < L.σ → ContDiffOn ℝ 2 g (Ici 0)) := by
  let χ : ContDiffBump (0:ℝ) := ⟨R+2,R+3,by linarith,by norm_num⟩
  let g (y : ℝ) := χ y*f y
  have hc : ContDiff ℝ 2 (χ : ℝ → ℝ) := χ.contDiff
  have hc₁ : ContDiff ℝ 1 (χ : ℝ → ℝ) := hc.of_le (by norm_num)
  have he (y : ℝ) (hy : y ∈ Ioo (-(R+2)) (R+2)) : g =ᶠ[𝓝 y] f := by
    have H : y ∈ ball (0:ℝ) χ.rIn := by
      rw [mem_ball,Real.dist_eq,sub_zero]
      exact abs_lt.mpr hy
    exact (χ.eventuallyEq_one_of_mem_ball H).mono (fun z hz => by
      change χ z = 1 at hz
      simp [g,hz])
  have hg (y : ℝ) : 0 ≤ g y ∧ g y ≤ f y :=
    ⟨mul_nonneg χ.nonneg (hn y),by simpa only [one_mul] using mul_le_mul_of_nonneg_right χ.le_one (hn y)⟩
  have hP₁ : ContDiffOn ℝ 1 g (Ici 0) := hc₁.contDiffOn.mul hf.2.1
  have hN₂ : ContDiffOn ℝ 2 g (Iic 0) := hc.contDiffOn.mul hf.2.2.1
  refine ⟨g,hc.continuous.mul hf.1,hg,?_,?_,he,hP₁,hN₂,?_,?_⟩
  · intro y hy
    have H : χ y = 0 := χ.zero_of_le_dist (by
      simp only [χ,Real.dist_eq,sub_zero]
      exact (le_neg_of_le_neg hy).trans (neg_le_abs _))
    simp [g,H]
  · intro y hy
    have H : χ y = 0 := χ.zero_of_le_dist (by
      simp only [χ,Real.dist_eq,sub_zero]
      exact hy.trans (le_abs_self _))
    simp [g,H]
  · intro h
    obtain ⟨hP₂,h₀⟩ := hf.2.2.2.1 h
    have hFit : DifferentiableAt ℝ g 0 :=
      h₀.congr_of_eventuallyEq (he 0 ⟨by linarith,by linarith⟩)
    exact ⟨Renaud2019.Parisian.Bridges.contDiffOneFromOneSidedFit g
      (hN₂.of_le (by norm_num)) hP₁ hFit,hc.contDiffOn.mul hP₂⟩
  · intro h
    exact hc.contDiffOn.mul (hf.2.2.2.2.1 h)

-- Prove2me | solution 1 for PositivityTheory.Xgy.PetTie.integral_transfer
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T11:29:23.305295+00:00
-- url     : https://prove2.me/submissions/aa67a09c-fd8b-40dd-9686-649da8076267

import Mathlib

open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open scoped ENNReal

theorem solution {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    (C : ℝ≥0∞) {φ : A → ℂ} {ψ : B → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (h : ∀ G : ℂ → ℝ≥0∞, Measurable G → G 0 = 0 → ∫⁻ a, G (φ a) ∂μ = C * ∫⁻ b, G (ψ b) ∂ν) :
    ∫ a, φ a ∂μ = (C.toReal : ℂ) * ∫ b, ψ b ∂ν := by
  have h0 : MeasurableSet ({0}ᶜ : Set ℂ) := (measurableSet_singleton 0).compl
  have hm : (μ.map φ).restrict {0}ᶜ = C • (ν.map ψ).restrict {0}ᶜ := by
    ext S hS
    rw [Measure.smul_apply, Measure.restrict_apply hS, Measure.restrict_apply hS, smul_eq_mul]
    have hG : Measurable ((S ∩ {0}ᶜ).indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator (hS.inter h0)
    have := h ((S ∩ {0}ᶜ).indicator 1) hG (by simp)
    rw [← lintegral_map hG hφ, ← lintegral_map hG hψ, lintegral_indicator_one (hS.inter h0),
      lintegral_indicator_one (hS.inter h0)] at this
    exact this
  have key : ∀ {X : Type} [MeasurableSpace X] (m : Measure X) (f : X → ℂ), Measurable f →
      ∫ a, f a ∂m = ∫ z, z ∂((m.map f).restrict {0}ᶜ) := by
    intro X _ m f hf
    have e1 : ∫ a, f a ∂m = ∫ z, z ∂(m.map f) :=
      (integral_map hf.aemeasurable aestronglyMeasurable_id).symm
    rw [e1, ← integral_indicator h0]
    congr 1; ext z
    by_cases hz : z = 0 <;> simp [hz]
  rw [key μ φ hφ, key ν ψ hψ, hm, integral_smul_measure]
  simp

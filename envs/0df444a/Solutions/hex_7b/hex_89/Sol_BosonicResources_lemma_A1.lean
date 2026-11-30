-- Prove2me | solution 1 for BosonicResources.lemma_A1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T08:50:35.190642+00:00
-- url     : https://prove2.me/submissions/0c0591f1-5bdf-4d1c-9bbd-46af9b9f66cd

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources

/-- Lemma A.1 is the overlap formula `gaussian_overlap`, which holds for any two Gaussian states; the purity
hypothesis is not needed for the identity `Tr(ρ₁ρ₂) = det(Σ₁+Σ₂)^{-1/2} exp(…)`. -/
theorem solution {n : ℕ} (ρ₁ ρ₂ : State (Occupation (Fin n))) (μ₁ μ₂ : Fin n ⊕ Fin n → ℝ)
    (S₁ S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (h₁ : IsGaussianState ρ₁ μ₁ S₁) (h₂ : IsGaussianState ρ₂ μ₂ S₂) (_hp : IsPure ρ₁ ∨ IsPure ρ₂) :
    ∑' u : Occupation (Fin n), ∑' v : Occupation (Fin n), ρ₁.coefficients u v * ρ₂.coefficients v u =
      ((1 / Real.sqrt (S₁ + S₂).det *
        Real.exp (-(1 / 2) * ((μ₁ - μ₂) ⬝ᵥ ((S₁ + S₂)⁻¹ *ᵥ (μ₁ - μ₂)))) : ℝ) : ℂ) :=
  (gaussian_overlap ρ₁ ρ₂ μ₁ μ₂ S₁ S₂ h₁ h₂).2.2.2.2

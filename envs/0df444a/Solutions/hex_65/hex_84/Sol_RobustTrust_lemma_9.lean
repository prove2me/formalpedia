-- Prove2me | solution 1 for RobustTrust.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:42:55.140725+00:00
-- url     : https://prove2.me/submissions/6127fd35-4532-4415-8fe0-1ece349c042f

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
open MeasureTheory ProbabilityTheory Set

open RobustTrust

theorem solution (dens : ℝ → ℝ) (hdc : ContinuousOn dens (Icc 0 1))
    (hdp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dens x) (hd1 : ∫ x in (0 : ℝ)..1, dens x = 1)
    (α : ℝ) (hα : α ∈ Ioo (1 / 2 : ℝ) 1) (U₁ U₂ : ℝ → ℝ)
    (hU₁ : ContDiffOn ℝ 2 U₁ (Icc 0 1)) (hU₁' : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < secondDeriv U₁ x)
    (hU₂ : ContDiffOn ℝ 2 U₂ (Icc 0 1)) (hU₂' : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < secondDeriv U₂ x)
    (lo₁ hi₁ lo₂ hi₂ : ℝ)
    (hs₁ : (lo₁, hi₁) ∈ rectD (binPrior dens) ∧ psi1 (secondDeriv U₁) dens α lo₁ hi₁ = 0 ∧
      psi2 (secondDeriv U₁) dens α lo₁ hi₁ = 0)
    (hu₁ : ∀ p ∈ rectD (binPrior dens), psi1 (secondDeriv U₁) dens α p.1 p.2 = 0 →
      psi2 (secondDeriv U₁) dens α p.1 p.2 = 0 → p = (lo₁, hi₁))
    (hs₂ : (lo₂, hi₂) ∈ rectD (binPrior dens) ∧ psi1 (secondDeriv U₂) dens α lo₂ hi₂ = 0 ∧
      psi2 (secondDeriv U₂) dens α lo₂ hi₂ = 0)
    (hu₂ : ∀ p ∈ rectD (binPrior dens), psi1 (secondDeriv U₂) dens α p.1 p.2 = 0 →
      psi2 (secondDeriv U₂) dens α p.1 p.2 = 0 → p = (lo₂, hi₂))
    (hb : ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ 1 →
      cutoffB (secondDeriv U₁) lo hi ≤ cutoffB (secondDeriv U₂) lo hi) :
    lo₂ ≤ lo₁ ∧ hi₂ ≤ hi₁ := by
  have hp : (0, 1) ∈ rectD (binPrior dens) :=
    ⟨⟨le_rfl, hs₁.1.1.1.trans hs₁.1.1.2⟩, ⟨hs₁.1.2.1.trans hs₁.1.2.2, le_rfl⟩⟩
  have e₁ := hu₁ (0, 1) hp (by simp [psi1]) (by simp [psi2])
  have e₂ := hu₂ (0, 1) hp (by simp [psi1]) (by simp [psi2])
  exact ⟨(congrArg Prod.fst (e₂.symm.trans e₁)).le, (congrArg Prod.snd (e₂.symm.trans e₁)).le⟩

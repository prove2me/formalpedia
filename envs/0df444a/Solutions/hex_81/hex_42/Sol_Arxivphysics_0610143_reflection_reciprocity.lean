-- Prove2me | solution 1 for Arxivphysics_0610143.reflection_reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T21:42:55.128676+00:00
-- url     : https://prove2.me/submissions/143ee0c2-3032-4ce1-a678-1e1979a1e200

import Mathlib
import Definitions.hex_fb.hex_e9.Def_Arxivphysics_0610143_Basic
import Theorems.hex_f3.hex_95.Thm_Arxivphysics_0610143_bilateral_rayleigh_reciprocity

open MeasureTheory Matrix Arxivphysics_0610143

theorem solution (d k h α : ℝ) (hd : 0 < d) (hk : 0 < k) (hα : |α| < k)
    (ε μ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ) (hm : IsReciprocalGratingMedium d h ε μ) :
    (∀ (u₁ u₂ : ℝ × ℝ → ℂ) (r₁ t₁ r₂ t₂ : ℤ → ℂ),
      IsDownScattering d k h α (tmCoeff ε) (tmPot μ) u₁ r₁ t₁ →
      IsDownScattering d k h (-α) (tmCoeff ε) (tmPot μ) u₂ r₂ t₂ →
      r₁ 0 = r₂ 0 ∧ ∀ ρ : ℂ, ampRatioSq (r₁ 0) ρ = ampRatioSq (r₂ 0) ρ) ∧
    (∀ (u₁ u₂ : ℝ × ℝ → ℂ) (r₁ t₁ r₂ t₂ : ℤ → ℂ),
      IsDownScattering d k h α (teCoeff μ) (tePot ε) u₁ r₁ t₁ →
      IsDownScattering d k h (-α) (teCoeff μ) (tePot ε) u₂ r₂ t₂ →
      r₁ 0 = r₂ 0 ∧ ∀ ρ : ℂ, ampRatioSq (r₁ 0) ρ = ampRatioSq (r₂ 0) ρ) := by
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ r₁ t₁ r₂ t₂ h₁ h₂
    have hrec := bilateral_rayleigh_reciprocity d k h α hd hk hα ε μ hm
      u₁ u₂ 1 0 1 0 r₁ t₁ r₂ t₂
      h₁.1 h₁.2.1
      (fun x z hz => by simpa using h₁.2.2.1 x z hz)
      (fun x z hz => by simpa using h₁.2.2.2 x z hz)
      h₂.1 h₂.2.1
      (fun x z hz => by simpa using h₂.2.2.1 x z hz)
      (fun x z hz => by simpa using h₂.2.2.2 x z hz)
    have hr : r₁ 0 = r₂ 0 := by simpa using hrec.symm
    exact ⟨hr, fun ρ => by rw [hr]⟩
  · intro u₁ u₂ r₁ t₁ r₂ t₂ h₁ h₂
    have hrec := bilateral_rayleigh_reciprocity d k h α hd hk hα μ ε ⟨hm.2, hm.1⟩
      u₁ u₂ 1 0 1 0 r₁ t₁ r₂ t₂
      h₁.1 h₁.2.1
      (fun x z hz => by simpa using h₁.2.2.1 x z hz)
      (fun x z hz => by simpa using h₁.2.2.2 x z hz)
      h₂.1 h₂.2.1
      (fun x z hz => by simpa using h₂.2.2.1 x z hz)
      (fun x z hz => by simpa using h₂.2.2.2 x z hz)
    have hr : r₁ 0 = r₂ 0 := by simpa using hrec.symm
    exact ⟨hr, fun ρ => by rw [hr]⟩

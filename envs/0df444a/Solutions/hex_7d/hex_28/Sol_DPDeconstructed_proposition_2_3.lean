-- Prove2me | solution 1 for DPDeconstructed.proposition_2_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T12:24:38.622557+00:00
-- url     : https://prove2.me/submissions/31b3bda1-0525-4bfc-8ba4-32d80e63206f

import Mathlib
import Definitions.hex_4c.hex_e9.Def_DPDeconstructed_PlanFactorization

open DPDeconstructed DynProg PlanFactorization

theorem p23_Mσ_W₁W₀ {X A : Type*} {D : DynProg X A} (P : PlanFactorization D)
    (σ : D.Policy) {v : X → ℝ} (hv : v ∈ D.𝒱) (x : X) :
    ((D.Mσ σ (P.W₁ (P.W₀ v)) x : ℝ) : EReal) = D.H x (σ.1 x) v :=
  P.factor v hv ⟨(x, σ.1 x), σ.2.1 x⟩

theorem p23_W₀_fixed {X A : Type*} {D : DynProg X A} (P : PlanFactorization D)
    (σ : D.Policy) {v : X → ℝ} (hv : D.IsSigmaValue σ v) :
    D.Mσ σ (P.W₁ (P.W₀ v)) = v ∧ P.W₀ v ∈ P.calG ∧ P.Sσ σ (P.W₀ v) = P.W₀ v := by
  have h : D.Mσ σ (P.W₁ (P.W₀ v)) = v := by
    funext x
    have := p23_Mσ_W₁W₀ P σ hv.1 x
    rw [← (show (v x : EReal) = D.H x (σ.1 x) v from hv.2 x)] at this
    exact_mod_cast this
  exact ⟨h, ⟨v, hv.1, rfl⟩, by simp only [PlanFactorization.Sσ, h]⟩

theorem p23_Mσ_sigmaValue {X A : Type*} {D : DynProg X A} (P : PlanFactorization D)
    (σ : D.Policy) {g : D.SA → ℝ} (hg : g ∈ P.calG) (hfix : P.Sσ σ g = g) :
    D.IsSigmaValue σ (D.Mσ σ (P.W₁ g)) := by
  obtain ⟨u, hu, rfl⟩ := hg
  obtain ⟨w, hw, hweq⟩ := σ.2.2 u hu
  have hvw : D.Mσ σ (P.W₁ (P.W₀ u)) = w := by
    funext x
    have := p23_Mσ_W₁W₀ P σ hu x
    rw [← hweq x] at this
    exact_mod_cast this
  have hfix' : P.W₀ w = P.W₀ u := by
    rw [← hvw]; exact hfix
  refine ⟨hvw ▸ hw, fun x => ?_⟩
  rw [hvw]
  have := p23_Mσ_W₁W₀ P σ hw x
  rw [hfix', hvw] at this
  exact this

theorem solution {X A : Type*} [Nonempty X] {D : DynProg X A}
    (P : PlanFactorization D) (σ : D.Policy) :
    ((∃! g, g ∈ P.calG ∧ P.Sσ σ g = g) ↔ ∃! v, D.IsSigmaValue σ v) ∧
      ∀ (g : D.SA → ℝ) (v : X → ℝ),
        g ∈ P.calG → P.Sσ σ g = g → (∀ g' ∈ P.calG, P.Sσ σ g' = g' → g' = g) →
        D.IsSigmaValue σ v → (∀ v', D.IsSigmaValue σ v' → v' = v) →
        v = D.Mσ σ (P.W₁ g) ∧ g = P.W₀ v := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g, ⟨hg, hfix⟩, huniq⟩
    refine ⟨D.Mσ σ (P.W₁ g), p23_Mσ_sigmaValue P σ hg hfix, fun v' hv' => ?_⟩
    obtain ⟨h1, h2, h3⟩ := p23_W₀_fixed P σ hv'
    rw [← huniq _ ⟨h2, h3⟩, h1]
  · rintro ⟨v, hv, huniq⟩
    obtain ⟨_, h2, h3⟩ := p23_W₀_fixed P σ hv
    refine ⟨P.W₀ v, ⟨h2, h3⟩, fun g' ⟨hg', hfix'⟩ => ?_⟩
    rw [← hfix', PlanFactorization.Sσ, huniq _ (p23_Mσ_sigmaValue P σ hg' hfix')]
  · intro g v hg hfix hguniq hv hvuniq
    have e1 := hvuniq _ (p23_Mσ_sigmaValue P σ hg hfix)
    obtain ⟨_, h2, h3⟩ := p23_W₀_fixed P σ hv
    exact ⟨e1.symm, (hguniq _ h2 h3).symm⟩

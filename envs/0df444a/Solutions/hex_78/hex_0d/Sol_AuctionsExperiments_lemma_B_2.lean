-- Prove2me | solution 1 for AuctionsExperiments.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:02:51.712644+00:00
-- url     : https://prove2.me/submissions/04a8e547-7145-4f24-8649-40faadcc6124

import Mathlib
import Definitions.hex_69.hex_dc.Def_AuctionsExperiments_Lehmann

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open AuctionsExperiments

theorem solution {X₁ X₂ : Type*} [Lattice X₁] [Lattice X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] (Θ : Set ℝ) (H₂ : ℝ → Measure X₂) (φ : ℝ → X₂ → X₁)
    (hφ : IsMonotoneFamily Θ H₂ φ) (E E' : Set X₂) (hE : IsUpperSet E) (hE' : IsUpperSet E')
    (hsub : E' ⊆ E) (θ θ' : ℝ) (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (hlt : θ < θ') :
    (upperClosure (φ θ' '' E') : Set X₁) ⊆ upperClosure (φ θ '' E) := by
  intro z hz
  rw [SetLike.mem_coe, mem_upperClosure] at hz ⊢
  obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := hz
  exact ⟨φ θ x, ⟨x, hsub hx, rfl⟩, le_trans (hφ.2.2.1 θ' hθ' θ hθ hlt.le x) hle⟩

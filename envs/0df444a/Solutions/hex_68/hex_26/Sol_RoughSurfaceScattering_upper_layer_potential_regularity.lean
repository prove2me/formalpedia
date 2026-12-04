-- Prove2me | solution 1 for RoughSurfaceScattering.upper_layer_potential_regularity
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T03:56:29.285482+00:00
-- url     : https://prove2.me/submissions/6f5fd3b3-c26a-47f4-a0ac-fdcfd0f33b78
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_10.hex_b4.Thm_RoughSurfaceScattering_upper_layer_potential_jump_regularity

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace FLPx
lemma f_ge (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (t : ℝ) : finf f ≤ f t := by
  obtain ⟨-, -, ⟨C, hC⟩, -, -⟩ := hf
  exact ciInf_le ⟨-C, by rintro _ ⟨s, rfl⟩; have := hC s; rw [abs_le] at this; linarith⟩ t
end FLPx

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f) :
    (∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      (∀ s : ℝ, Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (doubleLayer f k a 1 φ (gpt f s) + singleLayer f k a 1 ψ (gpt f s) + φ s / 2))) ∧
      (∀ s : ℝ, Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (doubleLayer f k a 1 φ (gpt f s) + singleLayer f k a 1 ψ (gpt f s) - φ s / 2))) ∧
      Continuous (fun t => doubleLayer f k a 1 φ (gpt f t) + singleLayer f k a 1 ψ (gpt f t)) ∧
      (∃ g : ℝ → (R2 →L[ℝ] ℂ), Continuous g ∧ ∀ s : ℝ,
        Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x)
          (𝓝[Dplus f] (gpt f s)) (𝓝 (g s))) ∧
      (∀ h : ℝ, fsup f < h → ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
        ‖doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x‖ ≤ C ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x‖ ≤ C)) ∧
    (∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ C : ℝ,
        (∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
          ‖doubleLayer f k a 1 φ x‖ ≤ C * holderNorm1 f α φ ∧
          ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C * holderNorm1 f α φ) ∧
        (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
          ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ ∧
          ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm0 f α ψ)) := by
  exact (upper_layer_potential_jump_regularity f hf k hk α hα0 hα1 a
    (fun t => lt_of_lt_of_le ha (FLPx.f_ge f hf t))).1 ha

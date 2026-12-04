-- Prove2me | solution 1 for RoughSurfaceScattering.upper_layer_normal_derivative_limits
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T03:56:30.002021+00:00
-- url     : https://prove2.me/submissions/b12ddef5-15f6-48f1-9ec6-3626cc76419d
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
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    (∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ s : ℝ, ∃ c : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 c)) ∧
    (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ s : ℝ,
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s + ψ s / 2)) ∧
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s - ψ s / 2))) := by
  exact (upper_layer_potential_jump_regularity f hf k hk α hα0 hα1 a ha).2

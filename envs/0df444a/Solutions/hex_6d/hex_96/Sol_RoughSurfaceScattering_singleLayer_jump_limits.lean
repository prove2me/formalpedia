-- Prove2me | solution 1 for RoughSurfaceScattering.singleLayer_jump_limits
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T01:11:26.431097+00:00
-- url     : https://prove2.me/submissions/74721f4d-e4b4-430a-9d6f-de6e4705bb86
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_c1.hex_af.Thm_RoughSurfaceScattering_singleLayer_value_continuous
import Theorems.hex_0f.hex_bd.Thm_RoughSurfaceScattering_singleLayer_normal_limits

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    (∃ c : ℂ,
      Tendsto (fun x => singleLayer f k a 1 ψ x) (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => singleLayer f k a 1 ψ x) (𝓝[Dminus f] (gpt f s)) (𝓝 c)) ∧
    (∃ c d : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normalUp f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normalUp f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 d) ∧ c - d = -ψ s) := by
  have haf : ∀ t, 0 < (1 : ℝ) * (f t - a) := fun t => by
    have : finf f ≤ f t := by
      obtain ⟨-, -, ⟨C, hC⟩, -, -⟩ := hf
      exact ciInf_le ⟨-C, by rintro _ ⟨s, rfl⟩; have := hC s; rw [abs_le] at this; linarith⟩ t
    linarith
  obtain ⟨hp, hm⟩ := singleLayer_normal_limits f hf k hk α hα0 hα1 a 1 (Or.inl rfl) haf ψ hψ s
  have e : normalUp f s = -normal f s := rfl
  refine ⟨singleLayer_value_continuous f hf k hk α hα0 hα1 a ha ψ hψ s, _, _,
    hp.neg.congr fun x => by rw [e, map_neg], hm.neg.congr fun x => by rw [e, map_neg], by ring⟩

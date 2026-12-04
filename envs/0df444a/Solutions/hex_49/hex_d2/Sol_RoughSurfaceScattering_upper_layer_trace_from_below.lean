-- Prove2me | solution 1 for RoughSurfaceScattering.upper_layer_trace_from_below
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T03:20:40.624501+00:00
-- url     : https://prove2.me/submissions/59061667-6669-4243-8628-2148d37bd47b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_68.hex_26.Thm_RoughSurfaceScattering_upper_layer_potential_regularity

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
      (𝓝[Dminus f] (gpt f s))
      (𝓝 (doubleLayer f k a 1 φ (gpt f s) + singleLayer f k a 1 ψ (gpt f s) - φ s / 2)) := by
  exact ((upper_layer_potential_regularity f hf k hk α hα0 hα1 a ha).1 φ ψ hφ hψ).2.1 s

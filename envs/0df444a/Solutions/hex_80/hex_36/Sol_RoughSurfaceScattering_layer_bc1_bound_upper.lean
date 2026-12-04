-- Prove2me | solution 1 for RoughSurfaceScattering.layer_bc1_bound_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T03:20:59.777913+00:00
-- url     : https://prove2.me/submissions/d1455dc7-65e2-4cff-bfe3-a5d9fb0ab795
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_68.hex_26.Thm_RoughSurfaceScattering_upper_layer_potential_regularity

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (D0 : Set R2) (hD0 : IsOpen D0) (hb : Bornology.IsBounded D0) (hsub : D0 ⊆ Dplus f) :
    ∃ C : ℝ,
      (∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
        ‖doubleLayer f k a 1 φ x‖ ≤ C * holderNorm1 f α φ ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C * holderNorm1 f α φ) ∧
      (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
        ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ ∧
        ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm0 f α ψ) := by
  exact (upper_layer_potential_regularity f hf k hk α hα0 hα1 a ha).2 D0 hD0 hb hsub

-- Prove2me | solution 1 for RoughSurfaceScattering.upper_layer_grad_interior_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T03:20:51.764734+00:00
-- url     : https://prove2.me/submissions/b406859a-fc3c-4ad2-a6ae-2a221ab39f91
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_68.hex_26.Thm_RoughSurfaceScattering_upper_layer_potential_regularity

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h) :
    ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
      ‖fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((upper_layer_potential_regularity f hf kp hkp α hα0 hα1 hm hhm).1 φ ψ hφ hψ).2.2.2.2 h hh
  exact ⟨C, fun x hx hxh => (hC x hx hxh).2⟩

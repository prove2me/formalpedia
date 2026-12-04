-- Prove2me | solution 1 for RoughSurfaceScattering.mop_sup_stability
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T08:47:08.468892+00:00
-- url     : https://prove2.me/submissions/518e6bb6-0b46-47bb-b362-b6b6c1698d71
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_a9.hex_93.Thm_RoughSurfaceScattering_mop_sup_stability_class
import Theorems.hex_9b.hex_98.Thm_RoughSurfaceScattering_mop_injective

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (hinj : ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      Mop f kp km μ hm hp φ ψ = (fun _ => 0, fun _ => 0) → (∀ s, φ s = 0) ∧ ∀ s, ψ s = 0) :
    ∃ C : ℝ, ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      supNormGam φ + supNormGam ψ ≤
        C * (supNormGam (Mop f kp km μ hm hp φ ψ).1 + supNormGam (Mop f kp km μ hm hp φ ψ).2) :=
  mop_sup_stability_class f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp
    fun g hg hmg hpg φ ψ hφ hψ h0 =>
      mop_injective g hg kp km μ hpar α hα0 hα1 hm hp hmg hpg φ ψ hφ hψ h0

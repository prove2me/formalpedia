-- Prove2me | solution 1 for RoughSurfaceScattering.upper_potential_helmholtz_below
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:05:43.187606+00:00
-- url     : https://prove2.me/submissions/a3e2cd13-ee81-40eb-89fc-91cffe8c7e5d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_e3.hex_7c.Thm_RoughSurfaceScattering_upper_potential_c2_below
import Theorems.hex_05.hex_79.Thm_RoughSurfaceScattering_upper_potential_helmholtz_eq_below

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ContDiffOn ℝ 2 (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x)
        (Dminus f ∩ {x | hm < x 1}) ∧
      IsHelmholtzOn (Dminus f ∩ {x | hm < x 1}) kp
        (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x) := by
  exact ⟨upper_potential_c2_below f hf kp hkp α hα0 hα1 hm hhm φ ψ hφ hψ,
    upper_potential_helmholtz_eq_below f hf kp hkp α hα0 hα1 hm hhm φ ψ hφ hψ⟩

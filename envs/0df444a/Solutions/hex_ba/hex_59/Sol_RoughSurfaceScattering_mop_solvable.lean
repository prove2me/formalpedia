-- Prove2me | solution 1 for RoughSurfaceScattering.mop_solvable
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T06:44:09.861822+00:00
-- url     : https://prove2.me/submissions/a2643b24-85e8-4ed2-9e20-9e290913e33d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_9b.hex_98.Thm_RoughSurfaceScattering_mop_injective
import Theorems.hex_8e.hex_cd.Thm_RoughSurfaceScattering_mop_injective_surjective

open MeasureTheory
open RoughSurfaceScattering



theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ) (hpar : ParamCond kp km μ)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ) (hhm : hm < finf f) (hhp : fsup f < hp)
    (g1 g2 : ℝ → ℂ) (hg1 : IsBC1AlphaGam f α g1) (hg2 : IsBC0AlphaGam f α g2) :
    ∃ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ ∧ IsBC0AlphaGam f α ψ ∧
      Mop f kp km μ hm hp φ ψ = (g1, g2) :=
  mop_injective_surjective f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp
    (fun φ ψ hφ hψ h0 => mop_injective f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp φ ψ hφ hψ h0)
    g1 g2 hg1 hg2

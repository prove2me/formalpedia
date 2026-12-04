-- Prove2me | solution 1 for RoughSurfaceScattering.mop_injective_surjective
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:49:17.101366+00:00
-- url     : https://prove2.me/submissions/6bc5a0a0-8c89-48a0-9bb0-8726fe62d684
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_dc.hex_cd.Thm_RoughSurfaceScattering_mop_bounded_inverse_holder

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ) (hhm : hm < finf f)
    (hhp : fsup f < hp)
    (hinj : ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      Mop f kp km μ hm hp φ ψ = (fun _ => 0, fun _ => 0) → (∀ s, φ s = 0) ∧ ∀ s, ψ s = 0)
    (g1 g2 : ℝ → ℂ) (hg1 : IsBC1AlphaGam f α g1) (hg2 : IsBC0AlphaGam f α g2) :
    ∃ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ ∧ IsBC0AlphaGam f α ψ ∧
      Mop f kp km μ hm hp φ ψ = (g1, g2) := by
  obtain ⟨C, hC⟩ := mop_bounded_inverse_holder f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp
  obtain ⟨φ, ψ, hφ, hψ, hM, -⟩ := hC g1 g2 hg1 hg2
  exact ⟨φ, ψ, hφ, hψ, hM⟩

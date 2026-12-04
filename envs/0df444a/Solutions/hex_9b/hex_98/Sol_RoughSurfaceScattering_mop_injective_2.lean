-- Prove2me | solution 2 for RoughSurfaceScattering.mop_injective
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:28:46.466886+00:00
-- url     : https://prove2.me/submissions/128a2a97-0a16-441e-b10b-8a2d5261ad59
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_ab.hex_96.Thm_RoughSurfaceScattering_layer_ansatz_tsp_limits
import Theorems.hex_ea.hex_17.Thm_RoughSurfaceScattering_mop_potentials_vanish
import Theorems.hex_68.hex_21.Thm_RoughSurfaceScattering_tsp_homogeneous_zero

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ) (hpar : ParamCond kp km μ)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ) (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (h0 : Mop f kp km μ hm hp φ ψ = (fun _ => 0, fun _ => 0)) :
    (∀ s, φ s = 0) ∧ ∀ s, ψ s = 0 := by
  obtain ⟨hp', hm', Dup, Dum, h1, h2, hc1, hc2, hb1, hb2, hH1, hH2, ht1, ht2, ⟨β, C, hgp, hgm⟩,
    hU, hD⟩ := layer_ansatz_tsp_limits f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp
      (fun _ => 0) (fun _ => 0) φ ψ hφ hψ h0
  obtain ⟨z1, z2⟩ := tsp_homogeneous_zero f hf kp km μ hpar _ _ hp' hm' Dup Dum h1 h2 hc1 hc2
    hb1 hb2 hH1 hH2 ht1 ht2 ⟨β, C, fun x hx _ => hgp x hx, fun x hx _ => hgm x hx⟩ hU hD
  have hμ : (μ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hpar.2.2.1.ne')
  refine mop_potentials_vanish f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp φ ψ hφ hψ ?_ ?_
  · intro x hx
    have := z1 x hx
    have hx' : f (x 0) < x 1 := hx
    simpa [hx'] using this
  · intro x hx
    have := z2 x hx
    have hx' : x 1 < f (x 0) := hx
    simp only [hx', if_true, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hμ

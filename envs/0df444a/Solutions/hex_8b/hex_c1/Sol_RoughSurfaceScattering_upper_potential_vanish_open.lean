-- Prove2me | solution 1 for RoughSurfaceScattering.upper_potential_vanish_open
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T16:58:23.275061+00:00
-- url     : https://prove2.me/submissions/6578004a-71a9-46e8-8dea-68575081316b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_c0.hex_c5.Thm_RoughSurfaceScattering_upper_potential_cauchy_zero
import Theorems.hex_b6.hex_ef.Thm_RoughSurfaceScattering_helmholtz_zero_cauchy_slab

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hzp : ∀ x ∈ Dplus f, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0)
    (hzm : ∀ x ∈ Dminus f, doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x = 0) :
    ∃ V : Set R2, IsOpen V ∧ V.Nonempty ∧ V ⊆ Dminus f ∩ {x | hm < x 1} ∧
      ∀ x ∈ V, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0 := by
  obtain ⟨hC2, hH, h0, h1⟩ := upper_potential_cauchy_zero f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp
    φ ψ hφ hψ hzp hzm
  have hz := helmholtz_zero_cauchy_slab kp hpar.1 hm (finf f) hhm _ hC2 hH h0 h1
  obtain ⟨-, -, ⟨Cf, hCf⟩, -, -⟩ := hf
  have hbdd : BddBelow (Set.range f) := ⟨-Cf, by
    rintro _ ⟨t, rfl⟩; have := hCf t; rw [abs_le] at this; linarith⟩
  refine ⟨{x | hm < x 1 ∧ x 1 < finf f}, ?_, ?_, ?_, hz⟩
  · have hc : Continuous fun x : R2 => x 1 := by fun_prop
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  · refine ⟨pt 0 ((hm + finf f) / 2), ?_⟩
    simp [pt]
    constructor <;> linarith
  · intro x hx
    exact ⟨lt_of_lt_of_le hx.2 (ciInf_le hbdd (x 0)), hx.1⟩

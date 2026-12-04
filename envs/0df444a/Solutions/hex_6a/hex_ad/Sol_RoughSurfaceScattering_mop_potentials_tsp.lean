-- Prove2me | solution 1 for RoughSurfaceScattering.mop_potentials_tsp
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:39:02.358913+00:00
-- url     : https://prove2.me/submissions/17e5be78-086d-45de-8ef5-ecbf6d042f9a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_ab.hex_96.Thm_RoughSurfaceScattering_layer_ansatz_tsp_limits
import Theorems.hex_ea.hex_17.Thm_RoughSurfaceScattering_mop_potentials_vanish
import Theorems.hex_68.hex_21.Thm_RoughSurfaceScattering_tsp_homogeneous_zero

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (h0 : Mop f kp km μ hm hp φ ψ = (fun _ => 0, fun _ => 0)) :
    IsTSPSolution f kp km μ (fun _ => 0) (fun _ => 0)
      (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x)
      (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x)) := by
  -- Step 1: injectivity of M, via the corrected ansatz (same route as the sketch of mop_injective)
  have hinj : (∀ s, φ s = 0) ∧ ∀ s, ψ s = 0 := by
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
  -- Step 2: with zero densities both potentials vanish identically
  have hφ0 : φ = fun _ => 0 := funext hinj.1
  have hψ0 : ψ = fun _ => 0 := funext hinj.2
  have hz1 : (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x) = fun _ => 0 := by
    funext x; simp [doubleLayer, singleLayer, hφ0, hψ0]
  have hz2 : (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x))
      = fun _ => 0 := by
    funext x; simp [doubleLayer, singleLayer, hφ0, hψ0]
  rw [hz1, hz2]
  -- Step 3: the zero pair solves the homogeneous TSP
  obtain ⟨Cf, hCf⟩ := hf.2.2.1
  have hbddA : BddAbove (Set.range f) := ⟨Cf, by rintro _ ⟨t, rfl⟩; exact (abs_le.mp (hCf t)).2⟩
  have hbddB : BddBelow (Set.range f) := ⟨-Cf, by rintro _ ⟨t, rfl⟩; exact (abs_le.mp (hCf t)).1⟩
  have hlap : ∀ x : R2, Laplacian.laplacian (fun _ : R2 => (0 : ℂ)) x = 0 := fun x => by
    simp
  have hHel : ∀ (G : Set R2) (k : ℝ), IsHelmholtzOn G k (fun _ => 0) := fun G k x _ => by
    rw [hlap]; simp
  have hbc : ∀ S : Set R2, IsBC1On S (fun _ => (0 : ℂ)) (fun _ => 0) := fun S =>
    ⟨⟨continuousOn_const, continuousOn_const, fun x _ => hasFDerivAt_const 0 x⟩,
      0, fun x _ => by simp⟩
  refine ⟨fsup f + 1, finf f - 1, fun _ => 0, fun _ => 0, by linarith, by linarith,
    contDiffOn_const, contDiffOn_const, hbc _, hbc _, hHel _ _, hHel _ _,
    fun s => by simp, fun s => by simp, ⟨0, 0, fun x _ => by simp, fun x _ => by simp⟩, ?_, ?_⟩
  · refine ⟨hHel _ _, fsup f + 1, fun _ => 0, by simp, fun x hx => ?_, fun x _ => by simp⟩
    have hx1 : fsup f + 1 < x 1 := hx
    have : f (x 0) ≤ fsup f := le_ciSup hbddA (x 0)
    show f (x 0) < x 1; linarith
  · refine ⟨hHel _ _, finf f - 1, fun _ => 0, by simp, fun x hx => ?_, fun x _ => by simp⟩
    have hx1 : x 1 < finf f - 1 := hx
    have : finf f ≤ f (x 0) := ciInf_le hbddB (x 0)
    show x 1 < f (x 0); linarith

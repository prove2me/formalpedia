-- Prove2me | solution 1 for RoughSurfaceScattering.mop_potentials_vanish_strip
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T15:01:26.675175+00:00
-- url     : https://prove2.me/submissions/56186357-8c58-403d-aae8-e50d985043fc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_b2.hex_fe.Thm_RoughSurfaceScattering_upper_potential_helmholtz_below
import Theorems.hex_8b.hex_c1.Thm_RoughSurfaceScattering_upper_potential_vanish_open
import Theorems.hex_50.hex_c4.Thm_RoughSurfaceScattering_helmholtz_unique_continuation

open MeasureTheory
open RoughSurfaceScattering

/-- The region between the line `x₂ = h` and the graph of `f` is connected, as the continuous
image of `ℝ × (0,1)` under `(t, s) ↦ (t, h + s (f t - h))`. -/
lemma mpvs_connected (f : ℝ → ℝ) (hfc : Continuous f) (h : ℝ) (hh : ∀ t, h < f t) :
    IsConnected (Dminus f ∩ {x : R2 | h < x 1}) := by
  set g : ℝ × ℝ → R2 := fun p => p.1 • pt 1 0 + (h + p.2 * (f p.1 - h)) • pt 0 1 with hg
  have hgc : Continuous g := by
    simp only [hg]; fun_prop
  have hg0 : ∀ p : ℝ × ℝ, g p 0 = p.1 := fun p => by simp [hg, pt]
  have hg1 : ∀ p : ℝ × ℝ, g p 1 = h + p.2 * (f p.1 - h) := fun p => by simp [hg, pt]
  have himg : g '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) = Dminus f ∩ {x : R2 | h < x 1} := by
    ext x
    constructor
    · rintro ⟨p, ⟨-, hp0, hp1⟩, rfl⟩
      have hft := hh p.1
      refine ⟨?_, ?_⟩
      · show g p 1 < f (g p 0)
        rw [hg0, hg1]; nlinarith
      · show h < g p 1
        rw [hg1]; nlinarith
    · rintro ⟨hx1, hx2⟩
      have hx1' : x 1 < f (x 0) := hx1
      have hx2' : h < x 1 := hx2
      have hpos : 0 < f (x 0) - h := by linarith
      refine ⟨(x 0, (x 1 - h) / (f (x 0) - h)), ⟨Set.mem_univ _, ?_, ?_⟩, ?_⟩
      · exact div_pos (by linarith) hpos
      · rw [div_lt_one hpos]; linarith
      · ext i
        fin_cases i
        · simp [hg0]
        · show g _ 1 = x 1
          rw [hg1]; field_simp; ring
  rw [← himg]
  exact (isConnected_univ.prod (isConnected_Ioo (by norm_num))).image _ hgc.continuousOn

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hzp : ∀ x ∈ Dplus f, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0)
    (hzm : ∀ x ∈ Dminus f, doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x = 0) :
    ∀ x ∈ Dminus f, hm < x 1 → doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0 := by
  set G := Dminus f ∩ {x : R2 | hm < x 1}
  have hfc : Continuous f := hf.1.continuous
  have hc0 : Continuous fun x : R2 => x 0 := by fun_prop
  have hc1 : Continuous fun x : R2 => x 1 := by fun_prop
  have hGo : IsOpen G := (isOpen_lt hc1 (hfc.comp hc0)).inter (isOpen_lt continuous_const hc1)
  have hfinf : ∀ s, finf f ≤ f s := by
    obtain ⟨Cf, hCf⟩ := hf.2.2.1
    exact fun s => ciInf_le ⟨-Cf, by rintro _ ⟨t, rfl⟩; exact (abs_le.mp (hCf t)).1⟩ s
  have hGc : IsConnected G := mpvs_connected f hfc hm fun t => lt_of_lt_of_le hhm (hfinf t)
  obtain ⟨hC2, hH⟩ := upper_potential_helmholtz_below f hf kp hpar.1 α hα0 hα1 hm hhm φ ψ hφ hψ
  obtain ⟨V, hVo, hVne, hVG, hV0⟩ :=
    upper_potential_vanish_open f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp φ ψ hφ hψ hzp hzm
  have hH0 : IsHelmholtzOn G kp (fun _ : R2 => (0 : ℂ)) := by
    intro x _
    have : Laplacian.laplacian (fun _ : R2 => (0 : ℂ)) x = 0 := by
      simp
    simp [this]
  have key := helmholtz_unique_continuation kp G hGo hGc _ (fun _ => (0 : ℂ)) hC2 contDiffOn_const
    hH hH0 V hVo hVne hVG hV0
  exact fun x hx1 hx2 => key x ⟨hx1, hx2⟩

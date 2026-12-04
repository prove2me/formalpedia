-- Prove2me | solution 1 for RoughSurfaceScattering.lower_ansatz_boundary_limit
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T01:56:07.038582+00:00
-- url     : https://prove2.me/submissions/6ec43376-3a96-48ea-9521-866bbce9d66b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_78.hex_b9.Thm_RoughSurfaceScattering_lower_layer_boundary_trace
import Theorems.hex_f5.hex_f0.Thm_RoughSurfaceScattering_lower_layer_interior_bound

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace LBL

theorem inner (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km : ℝ) (hkm : 0 < km)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : h < finf f) :
    (∀ s : ℝ, Tendsto (fun x => doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))
        (𝓝[stripMinus f h] (gpt f s))
        (𝓝 (doubleLayer f km hp (-1) φ (gpt f s) +
          singleLayer f km hp (-1) ψ (gpt f s) + -(φ s / 2)))) ∧
      ∃ C : ℝ, ∀ x ∈ stripMinus f h, ‖doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2))‖ ≤ C := by
  obtain ⟨hlim, hcont⟩ := lower_layer_boundary_trace f hf km hkm α hα0 hα1 hp hhp φ ψ hφ hψ
  obtain ⟨C, hC⟩ := lower_layer_interior_bound f hf km hkm α hα0 hα1 hp hhp φ ψ hφ hψ h hh
  have hfc : Continuous f := hf.1.continuous
  have hcl : closure (Dminus f) ⊆ {x : R2 | x 1 ≤ f (x 0)} :=
    closure_minimal (fun x (hx : x 1 < f (x 0)) => (le_of_lt hx : x 1 ≤ f (x 0)))
      (isClosed_le (by fun_prop) (by fun_prop))
  have hgx : ∀ x : R2, x 1 = f (x 0) → x = gpt f (x 0) := fun x hx1 => by
    ext i; fin_cases i <;> simp [gpt, pt, hx1]
  set g : ℝ → ℂ := fun t => doubleLayer f km hp (-1) φ (gpt f t) +
    singleLayer f km hp (-1) ψ (gpt f t) + -(φ t / 2) with hg_def
  have hgc : Continuous g := hcont.add (hφ.1.1.div_const 2).neg
  have hvalΓ : ∀ x : R2, x 1 = f (x 0) →
      doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x +
        (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)) = g (x 0) := by
    intro x hx1
    have hn : ¬ x 1 < f (x 0) := by rw [hx1]; exact lt_irrefl _
    simp only [hn, if_false, hg_def]
    rw [← hgx x hx1]
  refine ⟨fun s => ?_, ⟨C, fun x hx => ?_⟩⟩
  · have hsub : stripMinus f h ⊆ Dminus f ∪ {x : R2 | x 1 = f (x 0)} := by
      intro x hx
      by_cases hxD : x 1 < f (x 0)
      · exact Or.inl hxD
      · exact Or.inr (le_antisymm (hcl hx.1) (not_lt.1 hxD))
    refine tendsto_nhdsWithin_mono_left hsub ?_
    rw [nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · refine (hlim s).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x 1 < f (x 0))
      simp [hx]
    · have h0 : Tendsto (fun x : R2 => x 0) (𝓝[{x : R2 | x 1 = f (x 0)}] (gpt f s)) (𝓝 s) := by
        have := ((by fun_prop : Continuous fun x : R2 => x 0).tendsto (gpt f s)).mono_left
          (nhdsWithin_le_nhds (s := {x : R2 | x 1 = f (x 0)}))
        simpa [gpt, pt] using this
      have := (hgc.tendsto s).comp h0
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x 1 = f (x 0))
      exact (hvalΓ x hx).symm
  · have hxh : h ≤ x 1 := not_lt.1 hx.2
    by_cases hxD : x 1 < f (x 0)
    · simp only [hxD, if_true, add_zero]
      exact hC x hxD hxh
    · have hx1 : x 1 = f (x 0) := le_antisymm (hcl hx.1) (not_lt.1 hxD)
      rw [hvalΓ x hx1]
      have hq := hgx x hx1
      have hxc : gpt f (x 0) ∈ closure (Dminus f) := hq ▸ hx.1
      have : (𝓝[Dminus f] (gpt f (x 0))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxc
      have hl : Tendsto (fun y => doubleLayer f km hp (-1) φ y + singleLayer f km hp (-1) ψ y)
          (𝓝[Dminus f] (gpt f (x 0))) (𝓝 (g (x 0))) := hlim (x 0)
      have hfl : finf f ≤ f (x 0) := by
        obtain ⟨-, -, ⟨C', hC'⟩, -, -⟩ := hf
        exact ciInf_le ⟨-C', by rintro _ ⟨t, rfl⟩; have := hC' t; rw [abs_le] at this; linarith⟩ _
      have hlt : h < (gpt f (x 0)) 1 := by simp [gpt, pt]; linarith
      have hev : ∀ᶠ y in 𝓝[Dminus f] (gpt f (x 0)),
          ‖doubleLayer f km hp (-1) φ y + singleLayer f km hp (-1) ψ y‖ ≤ C := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (((by fun_prop : Continuous fun y : R2 => y 1).continuousAt).eventually
            (lt_mem_nhds hlt))] with y hy hy2
        exact hC y hy hy2.le
      exact le_of_tendsto hl.norm hev

end LBL

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : h < finf f) :
    (∀ s : ℝ, Tendsto (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2))))
        (𝓝[stripMinus f h] (gpt f s))
        (𝓝 ((μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ (gpt f s) +
          singleLayer f km hp (-1) ψ (gpt f s) + -(φ s / 2))))) ∧
      ∃ C : ℝ, ∀ x ∈ stripMinus f h, ‖(μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))‖ ≤ C := by
  obtain ⟨hT, C, hC⟩ := LBL.inner f hf km hkm α hα0 hα1 hp hhp φ ψ hφ hψ h hh
  refine ⟨fun s => (hT s).const_mul _, ⟨‖(μ : ℂ)⁻¹‖ * C, fun x hx => ?_⟩⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)

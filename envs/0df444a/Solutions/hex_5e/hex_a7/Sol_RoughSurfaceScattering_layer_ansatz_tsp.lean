-- Prove2me | solution 1 for RoughSurfaceScattering.layer_ansatz_tsp
-- status  : ACCEPTED   (disprove)
-- author  : @もち
-- created : 2026-12-03T13:28:45.808296+00:00
-- url     : https://prove2.me/submissions/30e62fc5-ebe4-43e1-ae58-1963ee89fc7a

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory
open RoughSurfaceScattering

theorem solution : ¬ (∀ (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (g1 g2 φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hM : Mop f kp km μ hm hp φ ψ = (g1, g2)),
    IsTSPSolution f kp km μ g1 g2
      (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x)
      (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x))) := by
  intro H
  set f : ℝ → ℝ := fun _ => 0
  set φ : ℝ → ℂ := fun _ => 1
  set ψ : ℝ → ℂ := fun _ => 0
  have hf : IsBC1Alpha 1 f := by
    refine ⟨differentiable_const _, ?_, ⟨0, fun t => by simp [f]⟩, ⟨0, fun t => by simp [f]⟩,
      ⟨0, fun s t => by simp [f]⟩⟩
    simp only [f, deriv_const']; exact continuous_const
  have hfinf : finf f = 0 := by simp [finf, f]
  have hfsup : fsup f = 0 := by simp [fsup, f]
  have hsg : surfGrad f φ = fun _ => 0 := by
    funext s; simp [surfGrad, φ]
  have hφ : IsBC1AlphaGam f (1 / 2) φ := by
    refine ⟨⟨continuous_const, ⟨1, fun s => by simp [φ]⟩⟩, differentiable_const _, ?_⟩
    rw [hsg]
    exact ⟨continuous_const, ⟨0, fun s => by simp⟩, ⟨0, fun s t => by simp⟩⟩
  have hψ : IsBC0AlphaGam f (1 / 2) ψ :=
    ⟨continuous_const, ⟨0, fun s => by simp [ψ]⟩, ⟨0, fun s t => by simp [ψ]⟩⟩
  have hpar : ParamCond 1 2 1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hT := H f hf 1 2 1 hpar (1 / 2) (by norm_num) (by norm_num) (-1) 1 (by rw [hfinf]; norm_num)
    (by rw [hfsup]; norm_num) _ _ φ ψ hφ hψ rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htr, -⟩ := hT
  have h0 := htr 0
  simp only [Mop, doubleLayer, singleLayer, bdryInt, dnyGam, kerGam, ψ, φ, mul_zero, zero_mul,
    integral_zero, add_zero, sub_zero] at h0
  norm_num at h0

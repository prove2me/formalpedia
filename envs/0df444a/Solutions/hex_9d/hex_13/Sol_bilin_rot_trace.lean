-- Prove2me | solution 1 for bilin_rot_trace
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:08:57.264586+00:00
-- url     : https://prove2.me/submissions/c80a5588-0c17-45cc-a7e0-a584870574a5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem solution (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (e : ℂ) (he : ‖e‖ = 1) :
    B e e + B (e * I) (e * I) = B 1 1 + B I I := by
  obtain ⟨c, s⟩ := e
  have hn : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (⟨c, s⟩ : ℂ)
    rw [he, Complex.normSq_apply] at h
    simp only at h
    exact_mod_cast (by nlinarith [h] : c ^ 2 + s ^ 2 = 1)
  have h1 : (⟨c, s⟩ : ℂ) = (c : ℝ) • (1 : ℂ) + (s : ℝ) • I := by apply Complex.ext <;> simp
  have h2 : (⟨c, s⟩ : ℂ) * I = (-s : ℝ) • (1 : ℂ) + (c : ℝ) • I := by apply Complex.ext <;> simp
  rw [h2, h1]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  simp only [Complex.real_smul]
  push_cast
  linear_combination (B 1 1 + B I I) * hn

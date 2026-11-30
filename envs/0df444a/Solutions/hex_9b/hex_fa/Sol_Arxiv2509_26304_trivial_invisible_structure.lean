-- Prove2me | solution 1 for Arxiv2509_26304.trivial_invisible_structure
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T09:24:38.16111+00:00
-- url     : https://prove2.me/submissions/6ec8f46d-c9da-4e1e-ac1c-78e3b9a69a65

import Mathlib
import Definitions.hex_f8.hex_c9.Def_Arxiv2509_26304_Basic

open Filter Topology MeasureTheory
open Arxiv2509_26304
theorem solution (eta0 k : ℝ) (heta0 : 0 < eta0) (hk : 0 < k)
    (w₁ w₂ : HorizontalWall) (hw : w₁.c ≠ w₂.c) :
    (∀ p ∈ wallsGamma w₁ w₂, partialY (planeWaveH k 0) p = 0) ∧
    IsWallsNeumannSolution k w₁ w₂ (planeWaveH k 0) (fun _ => 0) (fun _ => 0) ∧
    (∀ F : ℝ → ℂ, HasFarFieldAmplitude k (fun _ => 0) F → ∀ θ : ℝ, F θ = 0) ∧
    (∀ r : ℝ, 0 < r → scatteringCrossSection eta0 k 0 (fun _ => 0) r = 0) := by
  have hY : ∀ p : ℝ × ℝ, partialY (planeWaveH k 0) p = 0 := by
    intro p
    simp [partialY, planeWaveH]
  refine ⟨fun p _ => hY p, ?_, ?_, ?_⟩
  · have hP0 : ∀ q : ℝ × ℝ, partialY (fun _ : ℝ × ℝ => (0:ℂ)) q = 0 := by
      intro q; simp [partialY]
    have hX0 : ∀ q : ℝ × ℝ, partialX (fun _ : ℝ × ℝ => (0:ℂ)) q = 0 := by
      intro q; simp [partialX]
    have hN : ∀ w : HorizontalWall,
        SatisfiesNeumannOnWall (wallsOmega w₁ w₂) w (planeWaveH k 0) (fun _ => 0) := by
      intro w x _ _
      have e : partialY (fun _ : ℝ × ℝ => (0:ℂ)) = fun _ => 0 := funext hP0
      rw [e, hY, neg_zero]
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
    refine ⟨⟨contDiffOn_const, ?_⟩, hN w₁, hN w₂, ?_⟩
    · intro p _
      have e : partialX (fun _ : ℝ × ℝ => (0:ℂ)) = fun _ => 0 := funext hX0
      have e2 : partialY (fun _ : ℝ × ℝ => (0:ℂ)) = fun _ => 0 := funext hP0
      simp [laplacian2, e, e2, hX0, hP0]
    · refine ⟨0, 1, one_pos, fun r _ θ => ?_⟩
      simp
  · intro F hF θ
    obtain ⟨C, R₀, hR₀, h⟩ := hF
    by_contra hne
    have hε : 0 < ‖F θ‖ := norm_pos_iff.mpr hne
    set r := max R₀ (max 1 ((|C| + 1) / ‖F θ‖)) with hr
    have hrR : R₀ ≤ r := le_max_left _ _
    have hr1 : 1 ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
    have hrε : (|C| + 1) / ‖F θ‖ ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
    have hr0 : 0 < r := by linarith
    have hrF : |C| + 1 ≤ r * ‖F θ‖ := by
      rw [div_le_iff₀ hε] at hrε; linarith
    have hh := h r hrR θ
    have e : ‖Complex.exp (Complex.I * (k:ℂ) * (r:ℂ))‖ = 1 := by
      rw [show Complex.I * (k:ℂ) * (r:ℂ) = ((k*r:ℝ):ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [zero_sub, norm_neg, norm_mul, norm_div, e, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
    have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have ht : r ^ (-(3:ℝ) / 2) * r = (Real.sqrt r)⁻¹ := by
      rw [← Real.rpow_add_one (ne_of_gt hr0), Real.sqrt_eq_rpow, ← Real.rpow_neg hr0.le]
      norm_num
    set s := (Real.sqrt r)⁻¹ with hsdef
    have hs0 : 0 < s := inv_pos.mpr hs
    have h1 : 1 / Real.sqrt r = s := by rw [hsdef, one_div]
    rw [h1] at hh
    have h2 : s * ‖F θ‖ * r ≤ C * s := by
      calc s * ‖F θ‖ * r ≤ C * r ^ (-(3:ℝ) / 2) * r := mul_le_mul_of_nonneg_right hh hr0.le
        _ = C * s := by rw [mul_assoc, ht]
    have hC : C ≤ |C| := le_abs_self C
    nlinarith
  · intro r _
    simp [scatteringCrossSection, scatteredPower]



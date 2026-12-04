-- Prove2me | solution 1 for RoughSurfaceScattering.point_source_model_bound_phi0
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T02:34:15.654912+00:00
-- url     : https://prove2.me/submissions/dc2fedfa-6357-4093-a992-a280614b894a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_50.hex_e7.Thm_RoughSurfaceScattering_point_source_cutoff_data_regular
import Theorems.hex_c1.hex_66.Thm_RoughSurfaceScattering_point_source_model_h1_core
import Theorems.hex_31.hex_6e.Thm_RoughSurfaceScattering_tsp_exists

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (kp km μ : ℝ) (hpar : ParamCond kp km μ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
        ∃ χ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
          (∀ x ∈ Metric.ball (gpt f s0) 1, χ x = 1) ∧
        ∃ W : ℕ → (R2 → ℂ) × (R2 → ℂ),
          (∀ j : ℕ, 1 ≤ j → IsTSPSolution f kp km μ
            (fun s => ((μ⁻¹ - 1 : ℝ) : ℂ) * (χ (gpt f s) : ℂ) *
              Phi kp (gpt f s) (gpt f s0 - (δ / (j : ℝ)) • normal f s0))
            (fun _ => 0) (W j).1 (W j).2) ∧
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
            h1Norm D0 (fun x => (W j).2 x - (((μ - 1) / (μ * (μ + 1)) : ℝ) : ℂ) *
              Phi 0 x (gpt f s0 - (δ / (j : ℝ)) • normal f s0)) ≤ ENNReal.ofReal C := by
  obtain ⟨δ1, hδ1, hreg⟩ := point_source_cutoff_data_regular f hf lam hlam0 hlam1 hf2 kp km μ hpar s0
  obtain ⟨δ2, hδ2, hcore⟩ := point_source_model_h1_core f hf lam hlam0 hlam1 hf2 kp km μ hpar s0
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun δ hδ hδlt D0 hD0 hball hsub => ?_⟩
  have hδa : δ < δ1 := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδb : δ < δ2 := lt_of_lt_of_le hδlt (min_le_right _ _)
  let b : ContDiffBump (gpt f s0) := ⟨1, 2, by norm_num, by norm_num⟩
  have hχc : ContDiff ℝ (⊤ : ℕ∞) (b : R2 → ℝ) := b.contDiff
  have hχs : HasCompactSupport (b : R2 → ℝ) := b.hasCompactSupport
  have hχ1 : ∀ x ∈ Metric.ball (gpt f s0) 1, (b : R2 → ℝ) x = 1 := fun x hx =>
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have h0 : IsBC0AlphaGam f (1 / 2) (fun _ : ℝ => (0 : ℂ)) :=
    ⟨continuous_const, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hex : ∀ j : ℕ, ∃ u : (R2 → ℂ) × (R2 → ℂ), 1 ≤ j → IsTSPSolution f kp km μ
      (fun s => ((μ⁻¹ - 1 : ℝ) : ℂ) * ((b : R2 → ℝ) (gpt f s) : ℂ) *
        Phi kp (gpt f s) (gpt f s0 - (δ / (j : ℝ)) • normal f s0))
      (fun _ => 0) u.1 u.2 := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨u, hu⟩ := tsp_exists f hf kp km μ hpar (1 / 2) (by norm_num) (by norm_num) _ _
        (hreg δ hδ hδa _ hχc hχs j hj) h0
      exact ⟨u, fun _ => hu⟩
    · exact ⟨(0, 0), fun h => absurd h hj⟩
  choose W hW using hex
  exact ⟨b, hχc, hχs, hχ1, W, hW,
    hcore δ hδ hδb D0 hD0 hball hsub b hχc hχs hχ1 W hW⟩

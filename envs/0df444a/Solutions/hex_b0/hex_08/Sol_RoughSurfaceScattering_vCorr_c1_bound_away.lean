-- Prove2me | solution 1 for RoughSurfaceScattering.vCorr_c1_bound_away
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T23:17:27.250455+00:00
-- url     : https://prove2.me/submissions/ef22e551-1c70-4b9b-b318-8cc204b3933a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_64.hex_a1.Thm_RoughSurfaceScattering_vCorr_fderiv_bound_away
import Theorems.hex_bc.hex_21.Thm_RoughSurfaceScattering_dipole_pair_frontier_bound
import Theorems.hex_c4.hex_fb.Thm_RoughSurfaceScattering_laplace_double_layer_abs_bound

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (μ : ℝ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ x ∈ D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2),
            ‖vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
                (gpt f s0 + (δ / (j : ℝ)) • normal f s0) x‖ ≤ C ∧
            ‖fderiv ℝ (vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
                (gpt f s0 + (δ / (j : ℝ)) • normal f s0)) x‖ ≤ C := by
  obtain ⟨δ1, hδ1, H1⟩ := dipole_pair_frontier_bound f hf lam hlam0 hlam1 hf2 s0
  obtain ⟨δ2, hδ2, H2⟩ := vCorr_fderiv_bound_away f hf lam hlam0 hlam1 hf2 μ s0
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun δ hδ hδlt D0 hD0 hsub1 hsub2 => ?_⟩
  obtain ⟨M, hM⟩ := H1 δ hδ (lt_of_lt_of_le hδlt (min_le_left _ _)) D0 hD0 hsub1 hsub2
  obtain ⟨C2, hC2⟩ := H2 δ hδ (lt_of_lt_of_le hδlt (min_le_right _ _)) D0 hD0 hsub1 hsub2
  obtain ⟨K, hK⟩ := laplace_double_layer_abs_bound lam hlam0 hlam1 D0 hD0
  set M' := max M 0
  set c : ℝ := 2 * μ * (1 - μ) / (μ + 1) ^ 2
  refine ⟨max (|c| * (K * M')) C2, fun j hj x hx => ⟨?_, (hC2 j hj x hx).trans (le_max_right _ _)⟩⟩
  obtain ⟨hint, hKx⟩ := hK x hx.1
  refine le_trans ?_ (le_max_left _ _)
  set ν := (Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D0)
  have hpt : ∀ᵐ y ∂ν, ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y) *
        (dipoleSource 0 (gpt f s0 - (δ / (j : ℝ)) • normal f s0) (normal f s0) y +
          dipoleSource 0 (gpt f s0 + (δ / (j : ℝ)) • normal f s0) (normal f s0) y)‖ ≤
        ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖ * M' := by
    refine (ae_restrict_iff' isClosed_frontier.measurableSet).2 (Filter.Eventually.of_forall fun y hy => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM j hj y hy).trans (le_max_left _ _)) (norm_nonneg _)
  have hI := norm_integral_le_of_norm_le (hint.mul_const M') hpt
  rw [integral_mul_const] at hI
  unfold vCorr
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (hI.trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right hKx (le_max_right _ _)

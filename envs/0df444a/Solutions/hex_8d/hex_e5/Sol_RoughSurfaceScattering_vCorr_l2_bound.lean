-- Prove2me | solution 1 for RoughSurfaceScattering.vCorr_l2_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T14:17:04.066257+00:00
-- url     : https://prove2.me/submissions/5b864426-e6f6-409a-adf5-285f90a2916e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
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
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
            l2Norm D0 (vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
                  (gpt f s0 + (δ / (j : ℝ)) • normal f s0)) ≤ ENNReal.ofReal C := by
  obtain ⟨δ0, hδ0, H⟩ := dipole_pair_frontier_bound f hf lam hlam0 hlam1 hf2 s0
  refine ⟨δ0, hδ0, fun δ hδ hδ' D0 hD0 hb hs => ?_⟩
  obtain ⟨M, hM⟩ := H δ hδ hδ' D0 hD0 hb hs
  obtain ⟨K, hK⟩ := laplace_double_layer_abs_bound lam hlam0 hlam1 D0 hD0
  set c : ℝ := ‖((2 * μ * (1 - μ) / (μ + 1) ^ 2 : ℝ) : ℂ)‖
  set M0 := max M 0
  set K0 := max K 0
  set B : ℝ := c * (M0 * K0)
  have hV : volume D0 ≠ ⊤ := hD0.2.2.1.measure_lt_top.ne
  set V := (volume D0).toReal
  refine ⟨V ^ (1 / 2 : ℝ) * B, fun j hj => ?_⟩
  set ν : Measure R2 := (Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D0)
  have hfr : MeasurableSet (frontier D0) := isClosed_frontier.measurableSet
  have hpt : ∀ x ∈ D0, ‖vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
      (gpt f s0 + (δ / (j : ℝ)) • normal f s0) x‖ ≤ B := by
    intro x hx
    obtain ⟨hint, hle⟩ := hK x hx
    unfold vCorr
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hae : ∀ᵐ y ∂ν, ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y) *
        (dipoleSource 0 (gpt f s0 - (δ / (j : ℝ)) • normal f s0) (normal f s0) y +
          dipoleSource 0 (gpt f s0 + (δ / (j : ℝ)) • normal f s0) (normal f s0) y)‖ ≤
        M0 * ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖ := by
      refine ae_restrict_of_forall_mem hfr fun y hy => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_trans (hM j hj y hy) (le_max_left _ _))
        (norm_nonneg _)
    calc _ ≤ ∫ y, M0 * ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖ ∂ν :=
          norm_integral_le_of_norm_le (hint.const_mul M0) hae
      _ = M0 * ∫ y, ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖ ∂ν :=
          integral_const_mul _ _
      _ ≤ M0 * K0 := mul_le_mul_of_nonneg_left (le_trans hle (le_max_left _ _))
          (le_max_right _ _)
  have hae2 : ∀ᵐ x ∂(volume.restrict D0), ‖vCorr μ D0 (normal f s0)
      (gpt f s0 - (δ / (j : ℝ)) • normal f s0) (gpt f s0 + (δ / (j : ℝ)) • normal f s0) x‖ ≤ B :=
    ae_restrict_of_forall_mem hD0.1.measurableSet hpt
  have hB0 : 0 ≤ B := mul_nonneg (norm_nonneg _)
    (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  unfold l2Norm
  refine le_trans (eLpNorm_le_of_ae_bound hae2) (le_of_eq ?_)
  have e1 : ENNReal.ofReal (V ^ (1 / 2 : ℝ) * B) = ENNReal.ofReal (V ^ (1 / 2 : ℝ)) * ENNReal.ofReal B :=
    ENNReal.ofReal_mul (by positivity)
  have e2 : ENNReal.ofReal (V ^ (1 / 2 : ℝ)) = volume D0 ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hV]
  have e3 : (ENNReal.toReal 2)⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [Measure.restrict_apply_univ, e1, e2, e3]

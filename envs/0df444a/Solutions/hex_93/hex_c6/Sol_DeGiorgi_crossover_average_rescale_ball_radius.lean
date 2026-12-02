-- Prove2me | solution 1 for DeGiorgi.crossover_average_rescale_ball_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:24:17.756148+00:00
-- url     : https://prove2.me/submissions/cf827d0c-181c-49bd-9846-15b5b5a0ea97

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_ee.hex_1b.Def_DeGiorgi_Oscillation
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_9e.hex_77.Def_DeGiorgi_Crossover_LocalIntegrability
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma rescale_cov_helper_ball {x₀ : E} {R : ℝ} (hR : 0 < R) (f : E → ℝ) :
    ∫ z in Metric.ball (0 : E) 1, f (x₀ + R • z) =
      (R ^ Module.finrank ℝ E)⁻¹ * ∫ x in Metric.ball x₀ R, f x := by
  open scoped Pointwise in
  have hscale := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (x₀ + x))
    (Metric.ball (0 : E) 1) hR
  rw [show R • Metric.ball (0 : E) 1 = Metric.ball (0 : E) R from by
    rw [smul_unitBall hR.ne']
    simp [Real.norm_of_nonneg hR.le]] at hscale
  rw [hscale]
  congr 1
  rw [show Metric.ball x₀ R = (x₀ + ·) '' Metric.ball (0 : E) R from by simp]
  exact ((measurePreserving_add_left volume x₀).setIntegral_image_emb
    (MeasurableEquiv.addLeft x₀).measurableEmbedding f (Metric.ball (0 : E) R)).symm
omit [NeZero d] in
private theorem average_rescale_ball {x₀ : E} {R : ℝ} (hR : 0 < R) (f : E → ℝ) :
    ⨍ z in Metric.ball (0 : E) 1, f (x₀ + R • z) ∂volume =
      ⨍ y in Metric.ball x₀ R, f y ∂volume := by
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : E) 1) := by
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : E) (by norm_num : 0 < (1 : ℝ))).ne'
      measure_ball_lt_top.ne
  have hvol1_ne : volume.real (Metric.ball (0 : E) 1) ≠ 0 := ne_of_gt hvol1_pos
  have hvolR_eq :
      volume.real (Metric.ball x₀ R) =
        volume.real (Metric.ball (0 : E) 1) * R ^ d := by
    simp only [Measure.real]
    rw [MeasureTheory.Measure.addHaar_ball_of_pos volume x₀ hR]
    have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
    rw [ENNReal.toReal_mul, hfin, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
    ring
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq]
  rw [show (∫ z in Metric.ball (0 : E) 1, f (x₀ + R • z) ∂volume) =
      (R ^ d)⁻¹ * ∫ y in Metric.ball x₀ R, f y ∂volume by
        simpa using rescale_cov_helper_ball (x₀ := x₀) (R := R) hR f]
  have hRpow_ne : (R ^ d : ℝ) ≠ 0 := pow_ne_zero d hR.ne'
  have hscalar :
      (volume.real (Metric.ball (0 : E) 1))⁻¹ * (R ^ d)⁻¹ =
        (volume.real (Metric.ball x₀ R))⁻¹ := by
    rw [hvolR_eq]
    field_simp [hvol1_ne, hRpow_ne]
  calc
    (volume.real (Metric.ball (0 : E) 1))⁻¹ *
        ((R ^ d)⁻¹ * ∫ y in Metric.ball x₀ R, f y ∂volume)
        = ((volume.real (Metric.ball (0 : E) 1))⁻¹ * (R ^ d)⁻¹) *
            ∫ y in Metric.ball x₀ R, f y ∂volume := by ring
    _ = (volume.real (Metric.ball x₀ R))⁻¹ * ∫ y in Metric.ball x₀ R, f y ∂volume := by
          rw [hscalar]
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (f : E → ℝ) :
    ⨍ z in Metric.ball (0 : E) ρ, f (x₀ + R • z) ∂volume =
      ⨍ y in Metric.ball x₀ (R * ρ), f y ∂volume := by
  calc
    ⨍ z in Metric.ball (0 : E) ρ, f (x₀ + R • z) ∂volume
      = ⨍ z in Metric.ball (0 : E) 1, f (x₀ + R • (ρ • z)) ∂volume := by
          symm
          simpa [one_smul] using
            (average_rescale_ball (x₀ := (0 : E)) (R := ρ) hρ
              (fun z => f (x₀ + R • z)))
    _ = ⨍ z in Metric.ball (0 : E) 1, f (x₀ + (R * ρ) • z) ∂volume := by
          apply MeasureTheory.setAverage_congr_fun measurableSet_ball
          filter_upwards with z
          simp [smul_smul]
    _ = ⨍ y in Metric.ball x₀ (R * ρ), f y ∂volume := by
          simpa [smul_smul, mul_assoc] using
            (average_rescale_ball (x₀ := x₀) (R := R * ρ) (show 0 < R * ρ by positivity) f)
end DeGiorgi

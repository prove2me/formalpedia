-- Prove2me | solution 1 for DeGiorgi.regularizedLog_ball_meanOscillation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:37:06.870182+00:00
-- url     : https://prove2.me/submissions/7dacbd12-ecfd-4f0d-80ca-2eab95d2b592

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_95.hex_97.Thm_DeGiorgi_regularizedLog_unit_halfBall_meanOscillation
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5d.hex_3a.Thm_DeGiorgi_IsSolution_restrict_ball
import Theorems.hex_77.hex_f6.Thm_DeGiorgi_IsSubsolution_restrict_ball
import Theorems.hex_71.hex_cb.Thm_DeGiorgi_IsSupersolution_restrict_ball
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_e0.hex_9f.Thm_DeGiorgi_crossover_average_abs_sub_average_rescale_ball_radius
import Theorems.hex_93.hex_c6.Thm_DeGiorgi_crossover_average_rescale_ball_radius
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_d3.hex_18.Thm_DeGiorgi_rescaleToUnitBall_isSupersolution
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall x₀ R ⊆ Metric.ball (0 : E) 1)
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε) :
    let v := regularizedLogFun (u := u) hε
    (⨍ x in Metric.ball x₀ (R / 2 : ℝ),
        |v x - ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v y ∂volume| ∂volume) ≤
      c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := by
  intro v
  let ALoc : NormalizedEllipticCoeff d (Metric.ball x₀ R) :=
    NormalizedEllipticCoeff.restrict A (Metric.ball_subset_closedBall.trans hsub)
  let uR : E → ℝ := rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u
  let AR : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1) :=
    rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR ALoc
  have hsuperLoc : IsSupersolution ALoc.1 u :=
    hsuper.restrict_ball (d := d) Metric.isOpen_ball hR hsub
  have hposR : ∀ z ∈ Metric.ball (0 : E) 1, 0 < uR z := by
    intro z hz
    have hz_ball : x₀ + R • z ∈ Metric.ball x₀ R := by
      have hz_norm : ‖z‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, sub_zero] using hz
      rw [Metric.mem_ball, dist_eq_norm]
      have hnorm : ‖x₀ + R • z - x₀‖ = R * ‖z‖ := by
        rw [show x₀ + R • z - x₀ = R • z by abel, norm_smul, Real.norm_of_nonneg hR.le]
      rw [hnorm]
      nlinarith
    exact hu_pos _ (hsub <| Metric.mem_closedBall.2 (le_of_lt hz_ball))
  have hsuperR : IsSupersolution AR.1 uR := by
    change IsSupersolution
      (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR ALoc.1)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u)
    exact rescaleToUnitBall_isSupersolution (d := d) (x₀ := x₀) (R := R) hR ALoc.1 hsuperLoc
  have hunit :=
    regularizedLog_unit_halfBall_meanOscillation (d := d) (A := AR) hposR hsuperR hε
  have havg :
      ⨍ y in Metric.ball (0 : E) (1 / 2 : ℝ), regularizedLogFun (u := uR) hε y ∂volume =
        ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v y ∂volume := by
    have h := crossover_average_rescale_ball_radius (x₀ := x₀) (R := R) (ρ := (1 / 2 : ℝ)) hR (by norm_num) v
    rw [show R * (1 / 2 : ℝ) = R / 2 by ring] at h
    exact h
  have hrescale :
      (⨍ x in Metric.ball x₀ (R / 2 : ℝ),
        |v x - ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v y ∂volume| ∂volume) =
      (⨍ z in Metric.ball (0 : E) (1 / 2 : ℝ),
        |v (x₀ + R • z) - ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v y ∂volume| ∂volume) := by
    symm
    have h := crossover_average_abs_sub_average_rescale_ball_radius
      (u := v) (x₀ := x₀) (R := R) (ρ := (1 / 2 : ℝ)) hR (by norm_num)
    rw [show R * (1 / 2 : ℝ) = R / 2 by ring] at h
    exact h
  have hunit' :
      (⨍ z in Metric.ball (0 : E) (1 / 2 : ℝ),
        |v (x₀ + R • z) - ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v y ∂volume| ∂volume) ≤
      c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := by
    have hcomp :
        (fun z => regularizedLogFun (u := uR) hε z) =
          fun z => v (x₀ + R • z) := by
      funext z
      rfl
    have havg' :
        ⨍ y in Metric.ball (0 : E) (1 / 2 : ℝ), v (x₀ + R • y) ∂volume =
          ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v y ∂volume := by
      have h := crossover_average_rescale_ball_radius (x₀ := x₀) (R := R) (ρ := (1 / 2 : ℝ)) hR (by norm_num) v
      rw [show R * (1 / 2 : ℝ) = R / 2 by ring] at h
      exact h
    have hunit'' :
        (⨍ z in Metric.ball (0 : E) (1 / 2 : ℝ),
          |regularizedLogFun (u := uR) hε z -
              ⨍ y in Metric.ball (0 : E) (1 / 2 : ℝ),
                regularizedLogFun (u := uR) hε y ∂volume| ∂volume) ≤
        c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := by
      simpa [AR, ALoc, rescaleNormalizedCoeffToUnitBall, rescaleCoeffToUnitBall,
        NormalizedEllipticCoeff.restrict, EllipticCoeff.restrict] using hunit
    have hunit''' :
        (⨍ z in Metric.ball (0 : E) (1 / 2 : ℝ),
          |v (x₀ + R • z) -
              ⨍ y in Metric.ball (0 : E) (1 / 2 : ℝ), v (x₀ + R • y) ∂volume| ∂volume) ≤
        c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := by
      simpa [hcomp] using hunit''
    have hunit'''' := hunit'''
    rw [havg'] at hunit''''
    exact hunit''''
  rw [hrescale]
  exact hunit'
end DeGiorgi

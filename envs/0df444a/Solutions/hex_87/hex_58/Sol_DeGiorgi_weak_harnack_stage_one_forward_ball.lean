-- Prove2me | solution 1 for DeGiorgi.weak_harnack_stage_one_forward_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:36:54.437347+00:00
-- url     : https://prove2.me/submissions/20f4925c-9f3e-48a4-92bf-0d799df1cb91

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5d.hex_3a.Thm_DeGiorgi_IsSolution_restrict_ball
import Theorems.hex_77.hex_f6.Thm_DeGiorgi_IsSubsolution_restrict_ball
import Theorems.hex_71.hex_cb.Thm_DeGiorgi_IsSupersolution_restrict_ball
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_54.hex_53.Thm_DeGiorgi_crossover_integral_comp_affine_ball
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_d3.hex_18.Thm_DeGiorgi_rescaleToUnitBall_isSupersolution
import Theorems.hex_9f.hex_62.Thm_DeGiorgi_weak_harnack_stage_one_forward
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
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall x₀ R ⊆ Metric.ball (0 : E) 1)
    {u : E → ℝ} {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hpq : p < q) (hq1 : q < 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    (((R ^ Module.finrank ℝ E)⁻¹ *
        ∫ x in Metric.ball x₀ (R / 2 : ℝ),
          |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume)) ^
          (p * (((d : ℝ) - 2) / (q * (d : ℝ)))) ≤
      C_weakHarnack0Forward (d := d) hd *
        (A.1.Λ * p ^ 2 / (1 - q) ^ 2 + 1) ^ (((d : ℝ) * moserChi d) / 2) *
        ((R ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in Metric.ball x₀ R, |u x| ^ p ∂volume) := by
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
  have hbase := weak_harnack_stage_one_forward (d := d) hd AR hp hp1 hpq hq1 hposR hsuperR
  have hhalf_eq :
      ∫ z in Metric.ball (0 : E) (1 / 2 : ℝ),
          |uR z| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume =
        (R ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in Metric.ball x₀ (R / 2 : ℝ),
            |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume := by
    have h := crossover_integral_comp_affine_ball (x₀ := x₀) (R := R) (ρ := (1 / 2 : ℝ)) hR
      (fun x => |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2)))
    rw [show R * (1 / 2 : ℝ) = R / 2 by ring] at h
    exact h
  have hunit_eq :
      ∫ z in Metric.ball (0 : E) 1, |uR z| ^ p ∂volume =
        (R ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in Metric.ball x₀ R, |u x| ^ p ∂volume := by
    have h := crossover_integral_comp_affine_ball (x₀ := x₀) (R := R) (ρ := (1 : ℝ)) hR
      (fun x => |u x| ^ p)
    rw [mul_one] at h
    exact h
  rw [hhalf_eq, hunit_eq] at hbase
  simpa [AR, ALoc, rescaleNormalizedCoeffToUnitBall, rescaleCoeffToUnitBall,
    NormalizedEllipticCoeff.restrict, EllipticCoeff.restrict] using hbase
end DeGiorgi

-- Prove2me | solution 1 for DeGiorgi.regularizedLogMeasurable_ball_meanOscillation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:38:26.23563+00:00
-- url     : https://prove2.me/submissions/3b6f7617-43f4-45a7-b9be-93b4081658ce

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_60.hex_18.Thm_DeGiorgi_regularizedLog_ball_meanOscillation
import Theorems.hex_4b.hex_b1.Thm_DeGiorgi_regularizedLogMeasurable_ae_eq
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
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall x₀ R ⊆ Metric.ball (0 : E) 1)
    {ε : ℝ} (hε : 0 < ε) :
    let v := regularizedLogMeasurable (A := A) hu_pos hsuper hε
    (⨍ x in Metric.ball x₀ (R / 2 : ℝ),
        |v x - ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v y ∂volume| ∂volume) ≤
      c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := by
  intro v
  let v0 : E → ℝ := regularizedLogFun (u := u) hε
  have hbase :
      (⨍ x in Metric.ball x₀ (R / 2 : ℝ),
        |v0 x - ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v0 y ∂volume| ∂volume) ≤
      c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) :=
    regularizedLog_ball_meanOscillation (d := d) (A := A)
      (x₀ := x₀) (R := R) hR hsub hu_pos hsuper hε
  have hballsub : Metric.ball x₀ (R / 2 : ℝ) ⊆ Metric.ball (0 : E) 1 := by
    intro x hx
    apply hsub
    refine Metric.mem_closedBall.2 ?_
    have hx' : dist x x₀ < R / 2 := by simpa using hx
    have hhalf_le : R / 2 ≤ R := by linarith [hR]
    exact le_trans (le_of_lt hx') hhalf_le
  have hEq_restrict :
      v0 =ᵐ[volume.restrict (Metric.ball x₀ (R / 2 : ℝ))] v := by
    exact ae_mono (Measure.restrict_mono hballsub le_rfl)
      (regularizedLogMeasurable_ae_eq (d := d) (A := A) hu_pos hsuper hε)
  have hEq_ball :
      ∀ᵐ x ∂volume,
        x ∈ Metric.ball x₀ (R / 2 : ℝ) → v0 x = v x := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball] at hEq_restrict
    exact hEq_restrict
  have havg_eq :
      (⨍ y in Metric.ball x₀ (R / 2 : ℝ), v0 y ∂volume) =
        ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v y ∂volume := by
    exact MeasureTheory.setAverage_congr_fun measurableSet_ball hEq_ball
  let avg0 : ℝ := ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v0 y ∂volume
  let avg : ℝ := ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v y ∂volume
  have hosc_eq :
      ∀ᵐ x ∂volume,
        x ∈ Metric.ball x₀ (R / 2 : ℝ) → |v0 x - avg0| = |v x - avg| := by
    filter_upwards [hEq_ball] with x hx hxmem
    have hEqx : v0 x = v x := hx hxmem
    simp only [avg0, avg]
    rw [hEqx, havg_eq]
  have hosc_avg_eq :
      (⨍ x in Metric.ball x₀ (R / 2 : ℝ), |v0 x - avg0| ∂volume) =
        ⨍ x in Metric.ball x₀ (R / 2 : ℝ), |v x - avg| ∂volume := by
    exact MeasureTheory.setAverage_congr_fun measurableSet_ball hosc_eq
  calc
    (⨍ x in Metric.ball x₀ (R / 2 : ℝ),
      |v x - ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v y ∂volume| ∂volume)
        =
      (⨍ x in Metric.ball x₀ (R / 2 : ℝ),
        |v0 x - ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v0 y ∂volume| ∂volume) := by
          simpa [avg0, avg] using hosc_avg_eq.symm
    _ ≤ c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := hbase
end DeGiorgi

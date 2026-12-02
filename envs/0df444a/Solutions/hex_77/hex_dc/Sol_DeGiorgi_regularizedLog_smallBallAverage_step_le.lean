-- Prove2me | solution 1 for DeGiorgi.regularizedLog_smallBallAverage_step_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:38:25.695749+00:00
-- url     : https://prove2.me/submissions/034e5aa0-169b-49fc-b843-305600249275

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_60.hex_18.Thm_DeGiorgi_regularizedLog_ball_meanOscillation
import Theorems.hex_f1.hex_f1.Thm_DeGiorgi_regularizedLog_integrableOn_ball
import Theorems.hex_d0.hex_48.Thm_DeGiorgi_closedBall_subset_unitBall_of_mem_halfBall_of_le_eighth
import Theorems.hex_95.hex_35.Thm_DeGiorgi_ball_subset_unitBall_of_mem_halfBall_of_le_eighth
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_47.hex_64.Thm_DeGiorgi_abs_halfSubballAverage_sub_ballAverage_le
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
    {ε : ℝ} (hε : 0 < ε)
    {x y : E}
    (hx : x ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hy : y ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hxy : dist x y ≤ (1 / 48 : ℝ)) :
    let v := regularizedLogFun (u := u) hε
    |⨍ z in Metric.ball x (1 / 48 : ℝ), v z ∂volume -
        ⨍ z in Metric.ball y (1 / 48 : ℝ), v z ∂volume|
      ≤ (2 : ℝ) ^ (d + 1) *
          (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) := by
  intro v
  let c : E := midpoint ℝ x y
  have hr : 0 < (1 / 48 : ℝ) := by norm_num
  have hsubx : Metric.ball c ((1 / 48 : ℝ) / 2) ⊆ Metric.ball x (1 / 48 : ℝ) := by
    intro z hz
    have hcz : dist z c < (1 / 48 : ℝ) / 2 := by simpa [Metric.mem_ball] using hz
    have hcx : dist c x ≤ (1 / 48 : ℝ) / 2 := by
      calc
        dist c x = (1 / 2 : ℝ) * dist x y := by
          simp [c, dist_midpoint_left (𝕜 := ℝ)]
        _ ≤ (1 / 2 : ℝ) * (1 / 48 : ℝ) := by gcongr
        _ = (1 / 48 : ℝ) / 2 := by ring
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (dist_triangle z c x) (by linarith)
  have hsuby : Metric.ball c ((1 / 48 : ℝ) / 2) ⊆ Metric.ball y (1 / 48 : ℝ) := by
    intro z hz
    have hcz : dist z c < (1 / 48 : ℝ) / 2 := by simpa [Metric.mem_ball] using hz
    have hcy : dist c y ≤ (1 / 48 : ℝ) / 2 := by
      calc
        dist c y = (1 / 2 : ℝ) * dist x y := by
          simp [c, dist_midpoint_right (𝕜 := ℝ)]
        _ ≤ (1 / 2 : ℝ) * (1 / 48 : ℝ) := by gcongr
        _ = (1 / 48 : ℝ) / 2 := by ring
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (dist_triangle z c y) (by linarith)
  have hintx :
      IntegrableOn v (Metric.ball x (1 / 48 : ℝ)) volume :=
    regularizedLog_integrableOn_ball (d := d) (A := A) hu_pos hsuper
      (ball_subset_unitBall_of_mem_halfBall_of_le_eighth hx (by norm_num)) hε
  have hinty :
      IntegrableOn v (Metric.ball y (1 / 48 : ℝ)) volume :=
    regularizedLog_integrableOn_ball (d := d) (A := A) hu_pos hsuper
      (ball_subset_unitBall_of_mem_halfBall_of_le_eighth hy (by norm_num)) hε
  have hoscx :
      (⨍ z in Metric.ball x (1 / 48 : ℝ),
        |v z - ⨍ w in Metric.ball x (1 / 48 : ℝ), v w ∂volume| ∂volume) ≤
      c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := by
    have hRhalf : ((1 / 24 : ℝ) / 2) = (1 / 48 : ℝ) := by ring
    have hoscx' :=
      regularizedLog_ball_meanOscillation (d := d) (A := A)
        (x₀ := x) (R := (1 / 24 : ℝ)) (by norm_num)
        (closedBall_subset_unitBall_of_mem_halfBall_of_le_eighth hx (by norm_num))
        (u := u) hu_pos hsuper hε
    simpa [v, ← hRhalf] using hoscx'
  have hoscy :
      (⨍ z in Metric.ball y (1 / 48 : ℝ),
        |v z - ⨍ w in Metric.ball y (1 / 48 : ℝ), v w ∂volume| ∂volume) ≤
      c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := by
    have hRhalf : ((1 / 24 : ℝ) / 2) = (1 / 48 : ℝ) := by ring
    have hoscy' :=
      regularizedLog_ball_meanOscillation (d := d) (A := A)
        (x₀ := y) (R := (1 / 24 : ℝ)) (by norm_num)
        (closedBall_subset_unitBall_of_mem_halfBall_of_le_eighth hy (by norm_num))
        (u := u) hu_pos hsuper hε
    simpa [v, ← hRhalf] using hoscy'
  calc
    |⨍ z in Metric.ball x (1 / 48 : ℝ), v z ∂volume -
        ⨍ z in Metric.ball y (1 / 48 : ℝ), v z ∂volume|
        ≤
        |⨍ z in Metric.ball x (1 / 48 : ℝ), v z ∂volume -
            ⨍ z in Metric.ball c ((1 / 48 : ℝ) / 2), v z ∂volume| +
          |⨍ z in Metric.ball c ((1 / 48 : ℝ) / 2), v z ∂volume -
            ⨍ z in Metric.ball y (1 / 48 : ℝ), v z ∂volume| := by
            have habs :=
              abs_add_le
                (⨍ z in Metric.ball x (1 / 48 : ℝ), v z ∂volume -
                  ⨍ z in Metric.ball c ((1 / 48 : ℝ) / 2), v z ∂volume)
                (⨍ z in Metric.ball c ((1 / 48 : ℝ) / 2), v z ∂volume -
                  ⨍ z in Metric.ball y (1 / 48 : ℝ), v z ∂volume)
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using habs
    _ ≤ (2 : ℝ) ^ d *
          (⨍ z in Metric.ball x (1 / 48 : ℝ),
            |v z - ⨍ w in Metric.ball x (1 / 48 : ℝ), v w ∂volume| ∂volume) +
        (2 : ℝ) ^ d *
          (⨍ z in Metric.ball y (1 / 48 : ℝ),
            |v z - ⨍ w in Metric.ball y (1 / 48 : ℝ), v w ∂volume| ∂volume) := by
          gcongr
          · simpa [abs_sub_comm] using
              abs_halfSubballAverage_sub_ballAverage_le (u := v) hr hsubx hintx
          · simpa using
              abs_halfSubballAverage_sub_ballAverage_le (u := v) hr hsuby hinty
    _ ≤ (2 : ℝ) ^ (d + 1) *
          (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) := by
          have hxterm :
              (2 : ℝ) ^ d *
                  (⨍ z in Metric.ball x (1 / 48 : ℝ),
                    |v z - ⨍ w in Metric.ball x (1 / 48 : ℝ), v w ∂volume| ∂volume) ≤
                (2 : ℝ) ^ d * (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) := by
            exact mul_le_mul_of_nonneg_left hoscx (by positivity)
          have hyterm :
              (2 : ℝ) ^ d *
                  (⨍ z in Metric.ball y (1 / 48 : ℝ),
                    |v z - ⨍ w in Metric.ball y (1 / 48 : ℝ), v w ∂volume| ∂volume) ≤
                (2 : ℝ) ^ d * (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) := by
            exact mul_le_mul_of_nonneg_left hoscy (by positivity)
          have hsum_le := add_le_add hxterm hyterm
          have hpow :
              (2 : ℝ) ^ (d + 1) * (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) =
                (2 : ℝ) ^ d * (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) +
                  (2 : ℝ) ^ d * (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) := by
            rw [pow_succ']
            ring
          rw [hpow]
          exact hsum_le
end DeGiorgi

-- Prove2me | solution 1 for DeGiorgi.closedBall_twoMul_subset_unitBall_of_mem_halfBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:36:39.220157+00:00
-- url     : https://prove2.me/submissions/4736cf87-5ccb-4b56-bd15-658cc658d68a

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_d1.hex_7a.Thm_DeGiorgi_dist_add_lt_of_closedBall_subset_ball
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
    {x₀ z : E} {s : ℝ}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hs : 0 < s)
    (hsub : Metric.closedBall z s ⊆ Metric.ball x₀ (1 / 5 : ℝ)) :
    Metric.closedBall z (2 * s) ⊆ Metric.ball (0 : E) 1 := by
  have hdist : dist z x₀ + s < 1 / 5 := dist_add_lt_of_closedBall_subset_ball hs hsub
  have hs_small : s < 1 / 5 := by
    have hdist_nonneg : 0 ≤ dist z x₀ := dist_nonneg
    linarith
  intro y hy
  have hyz : dist y z ≤ 2 * s := by simpa using hy
  have hx₀_half : dist x₀ (0 : E) ≤ 1 / 2 := by
    simpa [dist_comm] using hx₀
  have hyx₀ : dist y x₀ < 2 / 5 := by
    calc
      dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle _ _ _
      _ ≤ 2 * s + dist z x₀ := by linarith
      _ < 2 / 5 := by linarith
  rw [Metric.mem_ball]
  calc
    dist y (0 : E) ≤ dist y x₀ + dist x₀ (0 : E) := dist_triangle _ _ _
    _ < 2 / 5 + 1 / 2 := by linarith
    _ < 1 := by norm_num
end DeGiorgi

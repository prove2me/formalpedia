-- Prove2me | solution 1 for DeGiorgi.closedBall_subset_unitBall_of_mem_closedBall_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:53.958847+00:00
-- url     : https://prove2.me/submissions/7387219a-eb50-4ed0-895b-86be21eed625

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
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
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {c : E} (hc : c ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    {r : ℝ} (_hr_nonneg : 0 ≤ r) (hr_quarter : r ≤ (1 / 4 : ℝ)) :
    Metric.closedBall c r ⊆ Metric.ball (0 : E) 1 := by
  intro x hx
  have hc' : dist c (0 : E) ≤ 1 / 2 := by
    simpa using hc
  have hx' : dist x c ≤ r := by
    simpa using hx
  refine Metric.mem_ball.2 ?_
  calc
    dist x (0 : E) ≤ dist x c + dist c (0 : E) := dist_triangle _ _ _
    _ ≤ r + 1 / 2 := by linarith
    _ ≤ 3 / 4 := by linarith
    _ < 1 := by norm_num
end DeGiorgi

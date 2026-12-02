-- Prove2me | solution 1 for DeGiorgi.ball_subset_ball_of_dist_add_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:02:48.935157+00:00
-- url     : https://prove2.me/submissions/b8350218-96ae-4a30-847e-b47e44a07cbf

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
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
    {c y : E} {r ρ : ℝ}
    (h : dist y c + ρ < r) :
    Metric.ball y ρ ⊆ Metric.ball c r := by
  intro z hz
  refine Metric.mem_ball.2 ?_
  have hz' : dist z y < ρ := by simpa using hz
  calc
    dist z c ≤ dist z y + dist y c := dist_triangle _ _ _
    _ < ρ + dist y c := by linarith
    _ = dist y c + ρ := by ring
    _ < r := h
end DeGiorgi

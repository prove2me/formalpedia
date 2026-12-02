-- Prove2me | solution 1 for DeGiorgi.pointwise_mem_essInterval_on_ball_inter_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:01:03.814154+00:00
-- url     : https://prove2.me/submissions/b7f7926a-4ef9-4a7c-b9c8-dc32346b0878

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_f4.hex_2d.Thm_DeGiorgi_pointwise_le_of_ae_le_on_ball_inter_half
import Theorems.hex_71.hex_46.Thm_DeGiorgi_pointwise_ge_of_ae_ge_on_ball_inter_half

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
    {u v : E → ℝ} {c x : E} {r : ℝ}
    (hx_half : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (hx_ball : x ∈ Metric.ball c r)
    (hv_cont : ContinuousOn v (Metric.ball (0 : E) (1 / 2 : ℝ)))
    (hvu : v =ᵐ[μ1] u)
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) u) :
    essInf u (ballMeasure c r) ≤ v x ∧ v x ≤ essSup u (ballMeasure c r) := by
  constructor
  · exact pointwise_ge_of_ae_ge_on_ball_inter_half
      (x := x) (c := c) (r := r) (m := essInf u (ballMeasure c r))
      hx_half hx_ball hv_cont hvu
      (ae_essInf_le (μ := ballMeasure c r) (f := u) (hf := hu_bdd_below))
  · exact pointwise_le_of_ae_le_on_ball_inter_half
      (x := x) (c := c) (r := r) (M := essSup u (ballMeasure c r))
      hx_half hx_ball hv_cont hvu
      (ae_le_essSup (μ := ballMeasure c r) (f := u) (hf := hu_bdd_above))
end DeGiorgi

-- Prove2me | solution 1 for DeGiorgi.moserHolderNorm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:52:01.093179+00:00
-- url     : https://prove2.me/submissions/be89675e-bb07-4392-8379-830f29ffd066

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀) :
    0 ≤ moserHolderNorm A u p₀ := by
  have hp₀_pos : 0 < p₀ := lt_trans zero_lt_one hp₀
  have hden_pos : 0 < p₀ - 1 := by
    linarith
  unfold moserHolderNorm
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact Real.rpow_nonneg A.1.Λ_nonneg _
  · have hratio_nonneg : 0 ≤ p₀ / (p₀ - 1) := by
      exact div_nonneg hp₀_pos.le hden_pos.le
    exact Real.rpow_nonneg hratio_nonneg _
  · refine Real.rpow_nonneg ?_ _
    refine integral_nonneg ?_
    intro z
    exact Real.rpow_nonneg (abs_nonneg _) _
end DeGiorgi
